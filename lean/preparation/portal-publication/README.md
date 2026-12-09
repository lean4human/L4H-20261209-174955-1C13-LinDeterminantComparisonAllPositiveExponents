# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lin’s determinant comparison for all positive real exponents

## Original statement

    For every integer $n\ge 1$, every pair of complex $n\times n$ positive semidefinite matrices $A,B$, and every real $p>0$, does the following inequality hold?
    
    $$
    \det\!\left(A^2+|AB|^p\right)\ge\det\!\left(A^2+|BA|^p\right).
    $$

## Source or original work

    Minghua Lin, On a determinantal inequality arising from diffusion tensor imaging, arXiv:1604.04141v1 (8 April 2016). Communications in Contemporary Mathematics 19 (2017), 1650044. DOI 10.1142/S0219199716500449. §4, printed and PDF p. 6, unnumbered “We may ask whether it is true” paragraph immediately before Conjecture 4.3. Matrix absolute value is defined in §1, p. 1.

## Definitions and assumptions

    For a complex square matrix $X$, write $X^*$ for its conjugate transpose and set $|X|=(X^*X)^{1/2}$, the unique positive semidefinite square root. The power $|X|^p$ is defined by applying $t\mapsto t^p$ to its nonnegative eigenvalues, including $0^p=0$ for $p>0$. The two matrices in the determinant comparison are positive semidefinite, so their determinants are real and nonnegative.
