# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ateş’s kernel question for the cyclic group of order nine

## Original statement

    This problem concerns the eighteen admissible families in the unresolved order-nine case that Fırat Ateş singled out in the final paragraph of Problem 7.1(b) on printed page 33, with $G=\mathbb{Z}/9\mathbb{Z}$, $H=3G$, and $n=3$. Determine the kernel of $\iota_\theta$ for each family.
    
    The following unique parametrization and exact kernel criterion come from Trureturing’s fixed solution. Prove that a family satisfies the stated assumptions exactly when it has the form below for a unique choice of $r\in\{1,-1\}$ and $a,b\in\{0,1,2\}$. For $h\in\{0,1,2\}$ the base map is given modulo nine by
    $$
    \kappa(3h)=3rh,\qquad
    \kappa(1+3h)=2+3a+3rh,\qquad
    \kappa(2+3h)=1+3b+3rh.
    $$
    The other outputs are $\theta_i(g)=\kappa(t_i+g)-\kappa(t_i)$, where $t_i$ is the representative of $i$ in $\{0,1,2\}$. Prove that the kernel is $\{0\}$ for $r=1$ and $H$ for $r=-1$, for every $a,b$.

## Source or original work

    Fırat Ateş, Relations among coset generators in Zappa–Szép products, arXiv preprint, version one, December eleven, 2026. Printed page thirty-three, the final paragraph of Problem Seven dot One, part B, which singles out the eighteen families in the unresolved order-nine case.

## Definitions and assumptions

    Use additive notation for $G=\mathbb{Z}/9\mathbb{Z}$ and let $H=3G$. Write $\bar g$ for the reduction of $g$ modulo three and index the right cosets by $i\in\mathbb{Z}/3\mathbb{Z}$. Let $\theta_i:G\to G$ be bijections satisfying
    $$
    \theta_i(g+h)=\theta_i(g)+\theta_{i+\bar g}(h)
    $$
    for all $i,g,h$. Set $\kappa=\theta_0$. Work in the branch where $\overline{\kappa(g)}\ne\bar g$ for some $g\in G$ and $\theta_i^{\circ 3}\ne\operatorname{id}_G$ for some state $i$, where the superscript denotes iteration.
    
    For each family $\theta$, let $M_3$ be the group on $A_g$ for $g\in G$ and $X_i$ for $i\in\mathbb{Z}/3\mathbb{Z}$ with relations
    $$
    A_0=1,\qquad A_g A_h=A_{g+h},\qquad
    X_i A_g=A_{\theta_i(g)}X_{i+\bar g},\qquad X_i^3=1
    $$
    for all indicated indices. The natural homomorphism is $\iota_\theta:G\to M_3$, $g\mapsto A_g$.
