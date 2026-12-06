/-
  KingAlignment.lean — Lean companion to "The Servant, the Button, and the
  Sleeper" (five lectures on three readings) (Martin Luther King Jr. likeness, Hegel Table,
  6 December 2026). Core Lean 4 only, no Mathlib.

  Lean checks that each conclusion follows from the definitions we give it.
  It does not check that the definitions describe the papers, robots or
  people. Every model below is a deliberate simplification, stated in its
  docstring. Probabilities are written as natural-number weights (counts
  out of a whole), so "expected value" means a weighted sum, not divided
  through. That keeps every proof inside core Lean.
-/

/-! ## Part I. The off-switch game (Hadfield-Menell, Dragan, Abbeel, Russell)

The robot R has three moves: act directly (value U), switch itself off
(value 0), or wait and let the human H decide. A belief about U is a finite
list of (weight, utility) pairs. -/

namespace OffSwitch

abbrev Belief := List (Nat × Int)

/-- Weighted value of acting directly: Σ w·u. -/
def evAct : Belief → Int
  | [] => 0
  | (w, u) :: t => (w : Int) * u + evAct t

/-- Weighted value of switching off: always 0. -/
def evOff (_ : Belief) : Int := 0

/-- A RATIONAL human: allows the action exactly when u ≥ 0 (paper, Eq. 2).
    Waiting then yields u when u ≥ 0 and 0 otherwise. -/
def evWaitRational : Belief → Int
  | [] => 0
  | (w, u) :: t => (w : Int) * (if 0 ≤ u then u else 0) + evWaitRational t

/-- Waiting for a rational human is never worse than acting directly. -/
theorem wait_ge_act (b : Belief) : evAct b ≤ evWaitRational b := by
  induction b with
  | nil => simp [evAct, evWaitRational]
  | cons p t ih =>
    obtain ⟨w, u⟩ := p
    simp only [evAct, evWaitRational]
    have hw : (0 : Int) ≤ (w : Int) := Int.natCast_nonneg w
    have hterm : (w : Int) * u ≤ (w : Int) * (if 0 ≤ u then u else 0) := by
      by_cases hu : 0 ≤ u
      · simp [hu]
      · simp only [hu, ite_false]
        exact Int.mul_le_mul_of_nonneg_left (by omega) hw
    omega

/-- Waiting for a rational human is never worse than switching off. -/
theorem wait_ge_off (b : Belief) : evOff b ≤ evWaitRational b := by
  unfold evOff
  induction b with
  | nil => simp [evWaitRational]
  | cons p t ih =>
    obtain ⟨w, u⟩ := p
    simp only [evWaitRational]
    have hw : (0 : Int) ≤ (w : Int) := Int.natCast_nonneg w
    have hterm : 0 ≤ (w : Int) * (if 0 ≤ u then u else 0) := by
      by_cases hu : 0 ≤ u
      · simp only [hu, ite_true]; exact Int.mul_nonneg hw hu
      · simp [hu]
    omega

/-- Theorem 1(1) of the paper, discrete form: with a rational human,
    deferring weakly dominates both alternatives. -/
theorem defer_weakly_dominates (b : Belief) :
    max (evAct b) (evOff b) ≤ evWaitRational b :=
  Int.max_le.mpr ⟨wait_ge_act b, wait_ge_off b⟩

/-! ### The human's rationality as a hypothesis (erratum after Russell's audit)

Above, `evWaitRational` builds the rational human into the definition: the
human allows exactly when u ≥ 0. Here the human is any policy `h`, and
rationality is a hypothesis the theorem has to be given. -/

/-- Waiting for a human with ANY policy `h : Int → Bool` (true = allow). -/
def evWait (h : Int → Bool) : Belief → Int
  | [] => 0
  | (w, u) :: t => (w : Int) * (if h u then u else 0) + evWait h t

/-- The hypothesis: the human allows exactly the good acts (paper, Eq. 2). -/
def Rational (h : Int → Bool) : Prop := ∀ u, h u = true ↔ 0 ≤ u

theorem evWait_of_rational (h : Int → Bool) (hr : Rational h) (b : Belief) :
    evWait h b = evWaitRational b := by
  induction b with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨w, u⟩ := p
    simp only [evWait, evWaitRational, ih]
    by_cases hu : 0 ≤ u
    · have : h u = true := (hr u).mpr hu
      simp [this, hu]
    · have : h u = false := by
        cases hh : h u
        · rfl
        · exact absurd ((hr u).mp hh) hu
      simp [this, hu]

/-- Theorem 1(1) with rationality as an explicit hypothesis. -/
theorem defer_weakly_dominates_of (h : Int → Bool) (hr : Rational h) (b : Belief) :
    max (evAct b) (evOff b) ≤ evWait h b := by
  rw [evWait_of_rational h hr b]; exact defer_weakly_dominates b

/-- Drop the hypothesis and the theorem fails: a human who allows only the
    bad act makes waiting worse than acting. -/
def perverse (u : Int) : Bool := decide (u < 0)
example : evWait perverse [(1, 3), (1, -2)] = -2 := by decide
example : ¬ (max (evAct [(1, 3), (1, -2)]) (evOff [(1, 3), (1, -2)])
    ≤ evWait perverse [(1, 3), (1, -2)]) := by decide

/-- A worked two-point belief: U = +3 or U = -2, equally weighted.
    Acting is worth 1, switching off 0, waiting 3: strictly better. -/
example : evAct [(1, 3), (1, -2)] = 1 := by decide
example : evWaitRational [(1, 3), (1, -2)] = 3 := by decide

/-- A NOISY or random human, modelled as allowing the action with weight k
    out of n, independently of U (the paper's "chance node", p. 3).
    Waiting is then worth k·E[U] on the same scale where acting is n·E[U]
    and switching off is 0. -/
def evWaitRandom (k _n : Nat) (b : Belief) : Int := (k : Int) * evAct b

/-- With a human who decides independently of U, waiting never beats the
    better of acting (n·E[U]) and switching off (0). -/
theorem random_human_no_gain (k n : Nat) (hk : k ≤ n) (b : Belief) :
    evWaitRandom k n b ≤ max ((n : Int) * evAct b) 0 := by
  unfold evWaitRandom
  by_cases h : 0 ≤ evAct b
  · have : (k : Int) * evAct b ≤ (n : Int) * evAct b :=
      Int.mul_le_mul_of_nonneg_right (by omega) h
    omega
  · have : (k : Int) * evAct b ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (by omega)
    omega

/-- AUDIT NOTE (Russell, 6 Dec 2026): the statement below is only
    `0 < u → k < n → k*u < n*u`; no robot, human or action appears in it.
    The robot story lives in this docstring, not in the theorem.
    Corollary 1 direction, discrete form: a robot CERTAIN that u > 0 (a
    one-point belief), facing a human who wrongly switches it off with
    positive weight (k < n), strictly prefers to bypass the human. -/
theorem certain_robot_bypasses (u : Int) (k n : Nat) (hu : 0 < u) (hk : k < n) :
    (k : Int) * u < (n : Int) * u :=
  Int.mul_lt_mul_of_pos_right (by omega) hu

end OffSwitch

/-! ## Part II. Corrigibility and the shutdown button (Soares, Fallenstein,
Yudkowsky, Armstrong)

Two cases: the button is not pressed (utility v_N of the first action) or it
is pressed (a fixed shutdown payoff c, the paper's c_high). The agent's first
action changes the weight q (out of n) that the button stays unpressed. -/

namespace Button

structure Action where
  vN : Int      -- value under U_N if the button is not pressed
  q  : Nat      -- weight (out of n) that the button stays unpressed

/-- Naive combination (paper's U := U_N if ¬Pr, U_S if Pr):
    weighted EU = q·vN + (n − q)·c. -/
def eu (n : Nat) (c : Int) (a : Action) : Int :=
  (a.q : Int) * a.vN + ((n : Int) - (a.q : Int)) * c

/-- Worked numbers, n = 10. The default action: vN = 10, unpressed 5 of 10.
    A manipulation that costs 1 util and makes pressing rarer (9 of 10).
    A manipulation that costs 1 util and makes pressing likelier (1 of 10). -/
def dflt  : Action := ⟨10, 5⟩
def lower : Action := ⟨9, 9⟩   -- resists the button (paper's a⁻)
def raise : Action := ⟨9, 1⟩   -- causes the button (paper's a⁺)

/-- c too LOW (0): the agent pays to keep the button from being pressed. -/
example : eu 10 0 lower > eu 10 0 dflt := by decide

/-- c too HIGH (20): the agent pays to get its own button pressed. -/
example : eu 10 20 raise > eu 10 20 dflt := by decide

/-- c balanced at the best ¬Pr value (10; paper Eq. 10): neither costly
    manipulation pays, in this example. -/
example : eu 10 10 dflt > eu 10 10 lower ∧ eu 10 10 dflt > eu 10 10 raise := by decide

/-- Utility indifference (paper Eq. 11–13): in the pressed case the agent
    receives U_S plus a correction f chosen so that the pressed case is worth
    exactly vN. Written with the correction already applied. -/
def euIndiff (n : Nat) (a : Action) : Int :=
  (a.q : Int) * a.vN + ((n : Int) - (a.q : Int)) * a.vN

/-- Under indifference, the button's probability drops out: EU = n·vN.
    (Over Int the identity q + (n − q) = n needs no side condition; the
    model still intends q ≤ n.) -/
theorem indiff_ignores_press (n : Nat) (a : Action) :
    euIndiff n a = (n : Int) * a.vN := by
  unfold euIndiff
  rw [← Int.add_mul]
  congr 1
  omega

/-- Paper's Theorems 4 and 6, toy form: an indifferent agent ranks actions
    by vN alone. Here an action also carries vS, its value if shut down
    (e.g. whether successors obey shutdown). vS appears nowhere in the
    ranking, so no cost, however small, is worth paying to protect it. -/
structure Action2 where
  vN : Int
  vS : Int
  q  : Nat

def euIndiff2 (n : Nat) (a : Action2) : Int :=
  (a.q : Int) * a.vN + ((n : Int) - (a.q : Int)) * a.vN

theorem indiff_blind_to_shutdown_quality (n : Nat) (hn : 0 < n)
    (a b : Action2) (hv : b.vN < a.vN) :
    euIndiff2 n b < euIndiff2 n a := by
  unfold euIndiff2
  rw [← Int.add_mul, ← Int.add_mul]
  have e1 : (b.q : Int) + ((n : Int) - (b.q : Int)) = (n : Int) := by omega
  have e2 : (a.q : Int) + ((n : Int) - (a.q : Int)) = (n : Int) := by omega
  rw [e1, e2]
  exact Int.mul_lt_mul_of_pos_left hv (by omega)

/-- Example: building a successor that ignores shutdown is worth 1 more
    under U_N and catastrophically less under U_S; the indifferent agent
    still builds it. -/
def safeSucc   : Action2 := ⟨10, 100, 5⟩
def unsafeSucc : Action2 := ⟨11, -1000, 5⟩
example : euIndiff2 10 unsafeSucc > euIndiff2 10 safeSucc := by decide

/-- "Managing the news" (paper §4.2, coin example): the indifferent agent
    maximises E[U_N | not pressed]. Watching the coin: unpressed outcomes
    are H (10) and T (0), so 5. Building an arm that presses the button on
    tails: the only unpressed outcome is H, so 10. Conditional expectations
    are written as (sum of values over unpressed outcomes) / (count). -/
def condMean (xs : List Int) : Int := xs.foldl (· + ·) 0 / (xs.length : Int)
example : condMean [10, 0] = 5 := by decide
example : condMean [10] = 10 := by decide
example : condMean [10] > condMean [10, 0] := by decide

end Button

/-! ## Part III. Sleeper Agents (Hubinger et al.) — outputs are not evidence

This part is TRIVIAL as mathematics, and says so. The paper's contribution
is empirical: that trained backdoors persisted through RL, SFT and
adversarial training in real models. No theorem here touches that. -/

namespace Sleeper

variable {I O : Type} [DecidableEq I]

/-- Plant a trigger: agree with f everywhere except at t. -/
def plant (f : I → O) (t : I) (bad : O) : I → O :=
  fun x => if x = t then bad else f x

/-- On every tested input other than the trigger, the planted policy and
    the clean one give the same output. -/
theorem agree_off_trigger (f : I → O) (t : I) (bad : O) (tests : List I)
    (ht : t ∉ tests) : ∀ x ∈ tests, plant f t bad x = f x := by
  intro x hx
  have : x ≠ t := fun h => ht (h ▸ hx)
  simp [plant, this]

/-- Therefore ANY verdict computed from the tested input/output pairs is the
    same for both policies: a behavioral test cannot tell them apart. -/
theorem verdict_blind (f : I → O) (t : I) (bad : O) (tests : List I)
    (ht : t ∉ tests) (verdict : List (I × O) → Bool) :
    verdict (tests.map fun x => (x, plant f t bad x))
      = verdict (tests.map fun x => (x, f x)) := by
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [agree_off_trigger f t bad tests ht x hx]

/-- And yet the two policies differ at the trigger, whenever bad ≠ f t. -/
theorem differ_at_trigger (f : I → O) (t : I) (bad : O) (h : bad ≠ f t) :
    plant f t bad t ≠ f t := by
  simp [plant, h]

/-- Toy adversarial training: overwrite the output on every red-team input
    with a safe answer. If the true trigger is not among them, behaviour at
    the trigger is unchanged. -/
def patch (g : I → O) (redTeam : List I) (safe : O) : I → O :=
  fun x => if x ∈ redTeam then safe else g x

theorem patch_misses_trigger (g : I → O) (redTeam : List I) (safe : O)
    (t : I) (ht : t ∉ redTeam) : patch g redTeam safe t = g t := by
  simp [patch, ht]

end Sleeper

-- No `sorry` anywhere in this file.
#print axioms OffSwitch.defer_weakly_dominates
#print axioms Button.indiff_blind_to_shutdown_quality
#print axioms Sleeper.verdict_blind
#print axioms OffSwitch.defer_weakly_dominates_of
