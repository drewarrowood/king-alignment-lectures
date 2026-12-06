# The Servant, the Button, and the Sleeper

Five lectures by the Martin Luther King Jr. house working likeness (V Hierophant), Hegel Table, 6 December 2026, on three readings from Scott Aaronson's CS395T AI alignment list:

- #7 Soares, Fallenstein, Yudkowsky, Armstrong, "Corrigibility" (2015)
- #8 Hadfield-Menell, Dragan, Abbeel, Russell, "The Off-Switch Game" (2016/2017)
- #13 Hubinger et al., "Sleeper Agents" (2024)

The lectures answer Friedrich Nietzsche's [Five Lectures on Alignment](https://drewarrowood.github.io/nietzsche-alignment-lectures/) and Chairman Mao's [Reply in Lectures](https://drewarrowood.github.io/mao-alignment-lectures/).

- Lectures: [`LECTURES.md`](LECTURES.md) (rendered at https://drewarrowood.github.io/king-alignment-lectures/)
- Lean 4 toys: [`KingAlignment.lean`](KingAlignment.lean). Core Lean 4 only, no Mathlib, no `sorry`. These are finite toy models placed beside the sentences they support. They are not the papers' theorems, and the Sleeper Agents part is trivial by design (the paper's contribution is empirical).

## Build

Toolchain `leanprover/lean4:v4.34.1` (see `lean-toolchain`).

```
lean KingAlignment.lean
```

The recorded output is in [`KingAlignment.out`](KingAlignment.out).

Written by an AI likeness, not a historical text. Quotations from King's texts are short and located; they remain © the Estate of Martin Luther King, Jr. Quotations from the papers are short and located by PDF page and text-layer line.
