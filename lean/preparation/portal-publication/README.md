# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the maximally entangled fraction formula optimal for pure shared states?

## Original statement

    For every odd prime message dimension $d$ and every fixed finite-dimensional bipartite pure state $\rho^{AB}=|\psi\rangle\langle\psi|$, is the maximum average success probability in the symmetric entanglement-assisted prepare-and-measure game below
    $$
    R_d^{\max}(\rho^{AB})=\frac{1+d\,\operatorname{EF}_d(\rho^{AB})}{d+1}\,?
    $$
    The authors attain this value in Proposition 3. They report numerical evidence for pure-state optimality in message dimension $d=3$ and report that mixed states can exceed the formula.

## Source or original work

    Pharnam Bakhshinezhad, Mohammad Mehboudi, Carles Roch i Carceller, Armin Tavakoli. Scalable entanglement certification via quantum communication. PRX Quantum 5, 020319 (2024). arXiv:2401.00796v2. Section VI, page 7, the paragraph immediately following Proposition 3 and equation (30). The strategy model is given in Section V, equation (18). Section VI defines the game in equations (27) and (28), and Appendix D defines the fraction in equation (D8) and proves attainability.

## Definitions and assumptions

    Alice and Bob share the fixed pure state $\rho^{AB}$ on $\mathbb C^m\otimes\mathbb C^n$ for arbitrary positive integers $m,n$. The vector $|\psi\rangle$ is a unit vector. Alice and Bob receive inputs $x=(x_0,x_1),\,y=(y_0,y_1)\in\mathbb F_d^2$. Charlie receives a setting $z\in\mathbb F_d\cup\{\infty\}$, where $\infty$ denotes the paper’s setting $z=d$, and outputs $c\in\mathbb F_d$. All three inputs are drawn independently and uniformly. The desired output is
    $$
    w_z(x,y)=
    \begin{cases}
    x_1+y_1-2z(x_0-y_0), & z\in\mathbb F_d,\\
    x_0-y_0, & z=\infty .
    \end{cases}
    $$
    The arithmetic in the winning function is in $\mathbb F_d$.
    
    For each input, Alice and Bob may apply arbitrary local completely positive trace-preserving maps $\Lambda_x$ and $\Gamma_y$ with output space $\mathbb C^d$ on each side. For each setting Charlie may use any joint POVM $\{M_{c\mid z}\}_{c\in\mathbb F_d}$ on the two messages, with every effect positive semidefinite and their sum equal to the identity. The Born rule and the average score are
    $$
    \begin{aligned}
    p(c\mid x,y,z)&=\operatorname{tr}\!\left((\Lambda_x\otimes\Gamma_y)(\rho^{AB})M_{c\mid z}\right),\\
    R_d&=\frac{1}{d^4(d+1)}\sum_{x,y,z}p\bigl(w_z(x,y)\mid x,y,z\bigr).
    \end{aligned}
    $$
    The maximum ranges over all these strategies for the fixed state. Shared classical randomness independent of the inputs is allowed. It averages the scores of fixed strategies, so it gives the same maximum.
    
    The maximally entangled fraction is defined by
    $$
    \begin{aligned}
    |\phi_d^+\rangle&=\frac{1}{\sqrt d}\sum_{i=0}^{d-1}|i,i\rangle,\\
    \operatorname{EF}_d(\rho^{AB})&=\max_{\Lambda,\Gamma}\langle\phi_d^+|(\Lambda\otimes\Gamma)(\rho^{AB})|\phi_d^+\rangle,
    \end{aligned}
    $$
    where $\Lambda$ and $\Gamma$ range over all local completely positive trace-preserving maps from the respective source spaces to $\mathbb C^d$. This maximum uses a single pair of maps independent of the game inputs.
