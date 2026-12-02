# Hobby–Rice theorem

**Statement.** For any $n$ integrable functions $g_1,\dots,g_n$ on $[0,1]$ there are at most $n$ cut points $0<\xi_1<\dots<\xi_r<1$ such that the integral of every $g_i$ with alternating signs $\pm1$ on the pieces is zero.

**Source.** A. Pinkus, "A simple proof of the Hobby–Rice theorem", *Proc. Amer. Math. Soc.* 60 (1976), 82–84 (original: C. R. Hobby and J. R. Rice, *Proc. Amer. Math. Soc.* 16 (1965), 665–670). Item on the 1000+ theorems list. As far as we could find, this is the first proof in Lean.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/HobbyRice/A.lean`](Theorems/HobbyRice/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/HobbyRice/B.lean`](Theorems/HobbyRice/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/HobbyRice/Equiv.lean`](Theorems/HobbyRice/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/HobbyRice/Proof.lean`](Theorems/HobbyRice/Proof.lean) | The proof of the theorem |
| [`data/tasks/HobbyRice.json`](data/tasks/HobbyRice.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Mathlib has no Borsuk–Ulam theorem, so we proved it first. `Theorems/HobbyRice/Lemmas/Tucker*.lean` proves Tucker's lemma on a centrally symmetric grid by a parity count, and `Lemmas/BorsukUlam.lean` and `Lemmas/Tucker.lean` derive the odd Borsuk–Ulam theorem (a continuous odd map $S^n\to\mathbb{R}^n$ has a zero) using uniform continuity on the compact sphere and a fine grid. `Lemmas/Pinkus.lean` then follows Pinkus: a point $x$ of $S^n$ cuts $[0,1]$ into pieces of length $x_k^2$ with signs $\operatorname{sgn} x_k$, the signed integrals form a continuous odd map, and its zero gives the cut points after merging neighbours of equal sign. Main Mathlib inputs: `intervalIntegral.continuous_primitive` and finset cardinality lemmas.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
