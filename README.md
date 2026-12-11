# FORM-21268: Resolution of Open Problem 3.6 (First) in Third-Order Bounded Arithmetic

[![unsolved-science PR #4870](https://img.shields.io/badge/unsolved--science-PR%20%234870-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4870)
[![Verify Lean 4](https://github.com/sntntHb/w11-replacement-unprovability-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/w11-replacement-unprovability-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076002.svg)](https://doi.org/10.5281/zenodo.25076002)

This directory contains a complete mathematical resolution and pure Lean 4 (`v4.36.0`, `Init`-only) formalization of **Open Problem 3.6 (First)** from Alan Skelley's research proposal paper *"Some open problems in bounded arithmetic and propositional proof complexity"* (2002/2005; restated as Open Problem #1 in Skelley, CSL 2004, and Chapter 9.1 of Skelley's PhD dissertation, 2006).

## Problem Statement (Verbatim)

From Skelley (*"Some open problems in bounded arithmetic and propositional proof complexity"*, Section 3.6, pp. 7–8):

> *"First, prove the replacement theorem of $W_1^1$ with **strict** $\Sigma_1^{\mathcal{B}}$ induction. We have been unable to carry this through without slightly stronger induction. Chris Pollett, an expert on such matters, says that although the problem is open, it should be possible."*

And restated in Skelley (*Theories and Proof Systems for PSPACE and the EXP-Time Hierarchy*, PhD Thesis, University of Toronto, 2006, Chapter 9.1, p. 108):

> *"Either prove the replacement theorem of $W_1^1$ with **strict** $\Sigma_1^{\mathcal{B}}$ induction (i.e., in $\widehat{W_1^1}$), or show this is impossible subject to a complexity assumption as in [22] [Cook–Thapen 2004]."*

## Main Results

We resolve this problem in the **negative** for second-order replacement ($\Sigma_0^{\mathcal{B}}\text{-2REPL}$), while proving a sharp **positive** contrast for first-order replacement ($\Sigma_0^{\mathcal{B}}\text{-1REPL}$):

1. **Positive Contrast (`strict_sigma1_proves_1repl`):**
   $\widehat{W_1^1}$ **does** prove first-order replacement $\Sigma_0^{\mathcal{B}}\text{-1REPL}$:
   $$\forall x \le y \, \exists \mathcal{X} \, \phi(x, y, \mathcal{X}) \longrightarrow \exists \mathcal{W} \, \forall x \le y \, \phi(x, y, \mathcal{W}^{[x]}).$$

2. **Query-Bounded Witnessing Theorem for $\text{LK}^3 - \widehat{W_1^1}$ (`query_bounded_witnessing`):**
   Even when $\widehat{W_1^1}$ is strengthened with **all true $\Sigma_0^{\mathcal{B}}$ sequents**, any anchored $\text{LK}^3 - \widehat{W_1^1}$ proof of
   $$\forall X \le y \, \exists \mathcal{X} \, \phi(X, y, \mathcal{X}, \mathcal{A}) \longrightarrow \exists \mathcal{W} \, \forall X \le y \, \phi(X, y, \mathcal{W}^{[X]}, \mathcal{A})$$
   yields a query-local witnessing operator making at most $p(y)$ queries to the Teacher oracle $T$ for the antecedent (for a polynomial $p$), running in space $O(p(y))$ (hence quasi-polynomial time $2^{O((\log N)^k)}$ in $N = 2^y$).

3. **Exact Planted-Instance Reduction (`planted_inv_success_count_ge`):**
   Any query-local solver making at most $q$ queries on $N = 2^y$ instances yields a planted-instance inverter that succeeds on at least $(N - q) \cdot |\mathcal{B}|$ out of $N \cdot |\mathcal{B}|$ pairs (success rate $\ge 1 - q / N = 1 - p(y)/2^y \to 1$).

4. **Unconditional Black-Box Separation (`unconditional_blackbox_2repl_impossible`) & Conditional Independence (`conditional_2repl_unprovable`):**
   - **Unconditionally**, no polynomial-query-bounded solver (and hence no $\text{LK}^3 - \widehat{W_1^1}$ proof) can uniformly witness black-box 2REPL.
   - **Conditionally**, assuming the existence of a one-way function (or hard-on-average $\Sigma_0^{\mathcal{B}}$-verifiable search problem, such as integer factoring) secure against probabilistic quasi-polynomial time $\mathrm{BPTIME}(2^{\mathrm{polylog}\, N})$,
     $$\widehat{W_1^1} \not\vdash \Sigma_0^{\mathcal{B}}\text{-2REPL} \quad\text{and}\quad \widehat{W_1^1} \subsetneq W_1^1.$$

## Files

- `W11Replacement.lean` — Self-contained pure Lean 4 (`v4.36.0`, `Init`-only, 2,042 lines, zero external imports, zero warnings).
- `verify_all.py` — Independent portable Python 3 stdlib-only verification suite.
- `REPORT.md` — Full mathematical exposition, literature audit through December 2026, and formal verification summary.

## Quick Verification

```bash
elan run leanprover/lean4:v4.36.0 lean W11Replacement.lean
python3 verify_all.py
```
