import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable def LinDeterminantComparison.absPow {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (p : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  cfc (fun x : ℝ => x ^ p) (CFC.sqrt (Xᴴ * X))

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
    A.PosSemidef → B.PosSemidef → ∀ p : ℝ, 0 < p →
      Complex.re (Matrix.det (A ^ 2 + LinDeterminantComparison.absPow (B * A) p)) ≤
        Complex.re (Matrix.det (A ^ 2 + LinDeterminantComparison.absPow (A * B) p))
