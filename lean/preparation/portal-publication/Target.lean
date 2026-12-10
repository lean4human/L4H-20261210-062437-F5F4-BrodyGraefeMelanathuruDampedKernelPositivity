import Mathlib

open scoped BigOperators ComplexOrder Classical
open Finset

/-- A density matrix is positive semidefinite and has trace one. -/
def DampedSpinKernelTarget.IsDensity {n : ℕ}
    (ρ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- Admissibility of doubled spin and magnetic quantum numbers. -/
def DampedSpinKernelTarget.SpinValid (j m : ℤ) : Prop := 0 ≤ j ∧ -j ≤ m ∧ m ≤ j ∧ (j - m) % 2 = 0

/-- All selection rules, including the triangle and parity conditions. -/
def DampedSpinKernelTarget.CGValid (j₁ m₁ j₂ m₂ J M : ℤ) : Prop :=
  DampedSpinKernelTarget.SpinValid j₁ m₁ ∧ DampedSpinKernelTarget.SpinValid j₂ m₂ ∧ DampedSpinKernelTarget.SpinValid J M ∧ M = m₁ + m₂ ∧
  J ≤ j₁ + j₂ ∧ j₁ - j₂ ≤ J ∧ j₂ - j₁ ≤ J ∧ (j₁ + j₂ + J) % 2 = 0

/-- Racah's closed formula for the Condon–Shortley Clebsch–Gordan coefficient.
Every argument is doubled; the prefactor's two square roots are combined.
Terms with a negative factorial argument are omitted. -/
noncomputable def DampedSpinKernelTarget.CG (j₁ m₁ j₂ m₂ J M : ℤ) : ℝ :=
  if DampedSpinKernelTarget.CGValid j₁ m₁ j₂ m₂ J M then
    let fac (a : ℤ) : ℝ := (a.toNat.factorial : ℝ)
    let A := (j₁ + j₂ - J) / 2
    let B := (j₁ - m₁) / 2
    let C := (j₂ + m₂) / 2
    let D := (J - j₂ + m₁) / 2
    let E := (J - j₁ - m₂) / 2
    Real.sqrt (((J + 1 : ℤ) : ℝ) *
      fac ((J + j₁ - j₂) / 2) * fac ((J - j₁ + j₂) / 2) * fac A /
      fac ((j₁ + j₂ + J) / 2 + 1) *
      fac ((J + M) / 2) * fac ((J - M) / 2) *
      fac ((j₁ + m₁) / 2) * fac B * fac C * fac ((j₂ - m₂) / 2)) *
      ∑ z ∈ Finset.range (A.toNat + 1),
        if (z : ℤ) ≤ A ∧ (z : ℤ) ≤ B ∧ (z : ℤ) ≤ C ∧
          0 ≤ D + z ∧ 0 ≤ E + z then
          (-1 : ℝ) ^ z /
            (fac z * fac (A - z) * fac (B - z) * fac (C - z) *
              fac (D + z) * fac (E + z))
        else 0
  else 0

/-- The standard Jz basis is ordered J, J-1, ..., -J. -/
noncomputable def DampedSpinKernelTarget.mag (n : ℕ) (i : Fin (n+1)) : ℤ := (n : ℤ) - 2 * (i : ℕ)

/-- Equation (12), with row m' and column m. -/
noncomputable def DampedSpinKernelTarget.T (n L : ℕ) (k : ℤ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => (Real.sqrt ((2 * (L : ℝ) + 1) / (n + 1)) *
    DampedSpinKernelTarget.CG n (DampedSpinKernelTarget.mag n j) (2 * (L : ℤ)) (2 * k) n (DampedSpinKernelTarget.mag n i) : ℝ)

/-- Equation (13), with the adjoint on the irreducible tensor. -/
noncomputable def DampedSpinKernelTarget.rhoCoeff {n : ℕ} (ρ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (L : ℕ) (k : ℤ) : ℂ :=
  Matrix.trace ((DampedSpinKernelTarget.T n L k).conjTranspose * ρ)

/-- Standard Legendre polynomial, obtained from Mathlib's shifted polynomial
P_L(1-2x) by the inverse affine substitution. -/
noncomputable def DampedSpinKernelTarget.legendre (L : ℕ) : Polynomial ℝ :=
  ((Polynomial.shiftedLegendre L).map (Int.castRingHom ℝ)).comp
    (Polynomial.C (1/2) * (1 - Polynomial.X))

/-- Associated Legendre function with the Condon–Shortley phase.
On -1 ≤ x ≤ 1, sqrt(1-x²)^m is exactly (1-x²)^(m/2). -/
noncomputable def DampedSpinKernelTarget.assocLegendre (L m : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^m * Real.sqrt (1 - x^2)^m *
    ((Polynomial.derivative^[m]) (DampedSpinKernelTarget.legendre L)).eval x

/-- sqrt(4π) times the Condon–Shortley harmonic of nonnegative order. -/
noncomputable def DampedSpinKernelTarget.Ypos (L m : ℕ) (θ φ : ℝ) : ℂ :=
  if m ≤ L then
    (Real.sqrt ((2 * (L : ℝ) + 1) * ((L-m).factorial : ℝ) /
      ((L+m).factorial : ℝ)) * DampedSpinKernelTarget.assocLegendre L m (Real.cos θ) : ℝ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
  else 0

/-- Negative orders obey Y_(L,-k) = (-1)^k conj(Y_(L,k)).
the function is zero outside |k| ≤ L. -/
noncomputable def DampedSpinKernelTarget.Y (L : ℕ) (k : ℤ) (θ φ : ℝ) : ℂ :=
  if 0 ≤ k then DampedSpinKernelTarget.Ypos L k.toNat θ φ
  else (-1 : ℂ)^k.natAbs * star (DampedSpinKernelTarget.Ypos L k.natAbs θ φ)

/-- The binomial ratio in (44) and (53). -/
noncomputable def DampedSpinKernelTarget.r (n L : ℕ) : ℝ := (n.choose L : ℝ) / ((n+L+1).choose L : ℝ)

/-- Equation (44), summing all multipoles and magnetic orders. -/
noncomputable def DampedSpinKernelTarget.F (n : ℕ) (σ γ t : ℝ) (ρ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (θ φ : ℝ) : ℂ :=
  ((n+1 : ℝ)^(-(1:ℝ)/2) : ℝ) *
    ∑ L ∈ Finset.range (n+1), ∑ k ∈ Finset.Icc (-(L:ℤ)) (L:ℤ),
      (Real.exp (-γ * (L:ℝ) * (L+1) * t / 2) * (DampedSpinKernelTarget.r n L)^(-σ/2) : ℝ) *
        DampedSpinKernelTarget.rhoCoeff ρ L k * star (DampedSpinKernelTarget.Y L k θ φ)

/-- The Husimi coefficient bound implies nonnegativity, as conjectured in Eq. (53). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ,
    ∀ γ : ℝ, 0 < γ → ∀ t : ℝ, 0 ≤ t →
      (∀ L : ℕ, L ≤ n → Real.exp (-γ * (L:ℝ) * (L+1) * t / 2) *
        (DampedSpinKernelTarget.r n L)^(-σ/2) ≤ (DampedSpinKernelTarget.r n L)^((1:ℝ)/2)) →
      ∀ ρ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ, DampedSpinKernelTarget.IsDensity ρ →
        ∀ θ φ : ℝ, 0 ≤ (DampedSpinKernelTarget.F n σ γ t ρ θ φ).re
