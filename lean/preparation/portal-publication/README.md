# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liu and DeBrota’s Conjecture Three on minimum orthogonality of projective two-design measurements

## Original statement

    Let $d$ and $n$ be positive integers with $n>d^2$. For a positive operator-valued measure (POVM) $G=(G_i)_{i=1}^n$ on $\mathbb C^d$, define its orthogonality measure by
    $$
    S(G)_{ij}=\operatorname{tr}(\sqrt{G_i}\sqrt{G_j}),
    \qquad O(G)=\|S(G)-I_n\|_{\mathrm F}^2,
    $$
    where $\sqrt{G_i}$ is the positive semidefinite square root, $I_n$ is the identity matrix and $\|\cdot\|_{\mathrm F}$ is the Frobenius norm.
    
    Show that for every such POVM $E$ forming a complex projective two-design and every POVM $F$ with the same dimension and number of effects, $O(E)\le O(F)$.

## Source or original work

    Yizhou Liu and John B. DeBrota, Relating measurement disturbance, information and orthogonality, Physical Review A, volume 104, article 052216, 2021. Appendix C, second subsection, More Effects, page eight, Conjecture Three.

## Definitions and assumptions

    A POVM $G=(G_i)_{i=1}^n$ here is a family of $n$ positive semidefinite effects and satisfies $\sum_{i=1}^n G_i=I_d$.
    
    For the design condition on $E$, every effect has rank one. Write $e_i=\operatorname{tr}(E_i)$, $P_i=E_i/e_i$ and $w_i=e_i/d$. The projections $P_i$ with the POVM weights $w_i$ satisfy the complex projective two-design moment identity
    $$
    \sum_{i=1}^n w_i(P_i\otimes P_i)=\frac{I_{d^2}+T}{d(d+1)},
    $$
    where $T$ interchanges the two tensor factors, so $T(x\otimes y)=y\otimes x$.
