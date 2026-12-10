# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Brody–Graefe–Melanathuru conjecture on damped angular-momentum kernel positivity

## Original statement

    Let $J\in\{1,\tfrac{3}{2},2,\ldots\}$ be a spin, $\sigma\in\mathbb{R}$ the Stratonovich–Weyl ordering parameter, $\gamma>0$ the isotropic Lindblad decoherence rate, and $t\ge 0$. For $L=0,\ldots,2J$ put
    $$
    r_{J,L}=\frac{\binom{2J}{L}}{\binom{2J+L+1}{L}},
    \qquad
    b_L(t)=e^{-\gamma L(L+1)t/2}r_{J,L}^{-\sigma/2}.
    $$
    For an initial spin-$J$ density matrix $\rho$ and a point $(\theta,\phi)$ on the unit sphere, the phase-space quasiprobability in Eq. (44) is
    $$
    F^\sigma_\rho(\theta,\phi,t)=
    \frac{1}{\sqrt{2J+1}}\sum_{L=0}^{2J}\sum_{k=-L}^{L}
    b_L(t)\,\operatorname{tr}\!\left((T^J_{L,k})^\dagger\rho\right)
    \,\overline{Y_L^k(\theta,\phi)}.
    $$
    The conjecture is that if $b_L(t)\le r_{J,L}^{1/2}$ for every $L$ (the Husimi $\sigma=-1$ coefficient bound), then $F^\sigma_\rho(\theta,\phi,t)\ge 0$ for every initial density matrix and every point on the sphere.

## Source or original work

    Dorje C. Brody, Eva-Maria Graefe and Rishindra Melanathuru, Phase-space measurements and decoherence for angular momentum systems, arXiv:2605.02696v1 (4 May 2026), doi:10.48550/arXiv.2605.02696. §VI, p. 8, the conjecture immediately after Eq. (52), including Eq. (53).

## Definitions and assumptions

    The matrix $\rho$ is complex, positive semidefinite and of trace one, in the spin basis $m=J,J-1,\ldots,-J$. In the convention of Eqs. (12)–(13),
    $$
    \langle J,m'|T^J_{L,k}|J,m\rangle
    =\sqrt{\frac{2L+1}{2J+1}}\,C^{Jm'}_{Jm,Lk}.
    $$
    Here $C^{Jm'}_{Jm,Lk}$ denotes the Condon–Shortley Clebsch–Gordan coefficient. The spherical harmonics use the paper's normalization $Y_L^k=\sqrt{4\pi}\,Y_{L,\mathrm{CS}}^k$ (p. 3, footnote 1). In Lean we use $n=2J$, all real spherical angle representatives, and the real part of the complex expansion for the nonnegativity test. The printed exponent in Eq. (53) omits $t$. The bound uses the time-dependent coefficient from Eq. (44), consistent with the text that follows Eq. (53).
