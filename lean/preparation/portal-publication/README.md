# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shortest length in the maximally entangled class of a qubit and two qudits of unequal dimensions

## Original statement

    For every pair of integers $d_2,d_3$ with $2\le d_2<d_3$, set $D=(2,d_2,d_3)$. Let $C_D$ be the maximally entangled class defined by the four kernel dimensions below, and let $L_D$ be the least number of nonzero coordinates in the chosen product basis among states in $C_D$. The conjecture is
    $$L_{(2,d_2,d_3)}=2d_2.$$
    
    In other words, for each such pair there is a state in $C_D$ with exactly $2d_2$ nonzero coordinates, and every state in $C_D$ has at least $2d_2$ nonzero coordinates.

## Source or original work

    Roman V. Buniy, Robert P. Feger, and Thomas W. Kephart, Decoherence and the Classes of Maximally Entangled States, first arXiv version, 2022. Page eighteen, Section Three, subsection C, the second clause of Conjecture Three dot Four.

## Definitions and assumptions

    Use a fixed product basis of $\mathbb{C}^2\otimes\mathbb{C}^{d_2}\otimes\mathbb{C}^{d_3}$ and write a state as its complex coordinate array $v=(v_{ijk})$. The index ranges are $1\le i\le 2$, $1\le j\le d_2$, and $1\le k\le d_3$. Define the three complex-linear flattenings by
    $$
    \begin{aligned}
    (F_1^v x)_{jk}&=\sum_i v_{ijk}x_i,\\
    (F_2^v y)_{ik}&=\sum_j v_{ijk}y_j,\\
    (F_3^v u)_{ij}&=\sum_k v_{ijk}u_k .
    \end{aligned}
    $$
    Here $x\in\mathbb{C}^2$, $y\in\mathbb{C}^{d_2}$, and $u\in\mathbb{C}^{d_3}$. The first three invariants are $n_a(v)=\dim_{\mathbb{C}}\ker F_a^v$ for $a=1,2,3$.
    
    The fourth invariant $n_{123}(v)$ is the complex dimension of the space of arrays $z$ of the same shape as $v$ satisfying
    $$
    \sum_{j,k}v_{ijk}z_{i'jk}=0,\qquad
    \sum_{i,k}v_{ijk}z_{ij'k}=0,\qquad
    \sum_{i,j}v_{ijk}z_{ijk'}=0 .
    $$
    Each equation holds for all choices of its free indices. Primed indices have the same ranges as the corresponding unprimed indices. All the contractions here are complex bilinear in the two arrays or vectors being contracted, with no complex conjugation.
    
    A state lies in $C_D$ if each of the four invariants attains its least value over all complex arrays of shape $D$ at that state. The length $L(v)$ counts the nonzero entries of $v$.
