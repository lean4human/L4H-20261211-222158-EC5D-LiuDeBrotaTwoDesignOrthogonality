import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ (d n : ℕ), 0 < d → d ^ 2 < n →
    let Effect := Matrix (Fin d) (Fin d) ℂ
    let isPOVM : (Fin n → Effect) → Prop := fun E =>
      (∀ i, (E i).PosSemidef) ∧ (∑ i, E i) = 1
    let isDesign : (Fin n → Effect) → Prop := fun E =>
      (∀ i, E i ≠ 0 ∧ ∃ v : Fin d → ℂ,
        (∑ a, Complex.normSq (v a)) = 1 ∧
          ∀ a b : Fin d, E i a b = Matrix.trace (E i) * (v a * star (v b))) ∧
      ∀ a b c k : Fin d,
        (∑ i : Fin n, E i a c * E i b k / Matrix.trace (E i)) =
          ((if a = c ∧ b = k then (1 : ℂ) else 0) +
            (if a = k ∧ b = c then (1 : ℂ) else 0)) / ((d : ℂ) + 1)
    let orthogonality : (Fin n → Effect) → ℝ := fun E =>
      ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq
          (Matrix.trace (CFC.sqrt (E i) * CFC.sqrt (E j)) -
            (if i = j then (1 : ℂ) else 0))
    ∀ E, isPOVM E → isDesign E → ∀ F, isPOVM F → orthogonality E ≤ orthogonality F
