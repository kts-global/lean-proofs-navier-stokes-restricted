# Navier-Stokes: restricted-data results in Lean 4

**Statements A and B remain open. This repository does not solve the Navier-Stokes problem.**

Each result here assumes an explicit extra condition on the initial data (for example, energy times gradient norm below a stated multiple of viscosity to the fourth power, or data close to a particular flow), then concludes that a smooth global solution exists for that data.

- Exact statements and hypotheses: `STATEMENTS.md`
- Periodic (B-type) conclusions are `SolTorus`; whole-space (A-type) conclusions are `SolR3`.
- Equivalences between the open statement (B) and Tao's ShortBound: https://github.com/kts-global/lean-proofs-tao-shortbound-global-regularity
- Two results (`solTorus_of_global`, `solTorus_synth_of_global`) assume a global solution already exists. They are not data classes.

## Check it
    lake exe cache get
    lake build
    lake env lean Audit.lean

Lean 4.34.1, Mathlib `d13f23b723b8`. The expected axioms are `propext`, `Classical.choice`, `Quot.sound`.

## Limits
Not externally peer reviewed. No independent specialist has checked that the Lean encodings match Fefferman's prose. No claim of novelty or priority is made for the individual bounds.

## Credit
Statements follow C. Fefferman's Clay problem description. The short-bound formulation is T. Tao's (arXiv:0710.1604). Some files derive from OpenAI's and Formal Conjectures' work (`NOTICE`). Licence: `LICENSING.md`.
