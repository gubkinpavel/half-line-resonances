# Gaps and inaccuracies in the manuscript

For each item, record the place in `resonances_half_line.tex`, what goes wrong, what was tried, and
whether the statements are affected.

The manuscript was read in full when the project was set up (25 December 2026), and no errors in the
proofs were noticed. On the same day all proofs were formalized; no errors or gaps in the arguments of
the manuscript were found. Remarks:

- Section 1: the boundary condition for `H_q` at zero is not named. The Dirichlet condition is meant.
- Section 1, "AI disclosure": the reference `\cite{}` to the formalization is empty.
- Theorem 1.1, Corollary 3.2, Theorem A.1: condition (1.3) implicitly contains the finiteness of `P_Γ`
  almost everywhere. In Lean the function `Q` is real-valued, so this condition is stated separately
  (see item 7 of the decision log in `PLAN.md`). The meaning of the theorems is not affected.
