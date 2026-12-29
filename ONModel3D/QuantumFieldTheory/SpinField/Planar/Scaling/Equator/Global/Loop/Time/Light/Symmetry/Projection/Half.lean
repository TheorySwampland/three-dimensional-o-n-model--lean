module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Projection.Support
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Halving the norm of a self-adjoint operator by subtracting a combination of projections. -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem norm_le_of_order_interval {B : H →L[ℂ] H} {c : ℝ}
    (hc : 0 ≤ c) (hB : IsSelfAdjoint B)
    (hlo : -(c • (1 : H →L[ℂ] H)) ≤ B) (hhi : B ≤ c • (1 : H →L[ℂ] H)) :
    ‖B‖ ≤ c := by
  rcases subsingleton_or_nontrivial (H →L[ℂ] H) with h | h
  · simpa [Subsingleton.elim B 0] using hc
  have hu : B ≤ algebraMap ℝ (H →L[ℂ] H) c := by
    rwa [Algebra.algebraMap_eq_smul_one]
  have hl : algebraMap ℝ (H →L[ℂ] H) (-c) ≤ B := by
    rwa [map_neg, Algebra.algebraMap_eq_smul_one]
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum B hB with hs | hs
  · exact (le_algebraMap_iff_spectrum_le hB).mp hu _ hs
  · exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum hB).mp hl _ hs)

/-- A self-adjoint operator in the algebra can be halved by a correction commuting with
any operator that commutes with its projections. -/
theorem projection_halve (D : VonNeumannAlgebra H) (X : H →L[ℂ] H)
    (h : ∀ e ∈ D, IsStarProjection e → Commute X e)
    {A : H →L[ℂ] H} (hA : A ∈ D) (hS : IsSelfAdjoint A) :
    ∃ C ∈ D, IsSelfAdjoint C ∧ Commute X C ∧ ‖A - C‖ ≤ ‖A‖ / 2 := by
  obtain ⟨P, hPD, hp, hpa, hap, hnp, hpn⟩ := sign_projection D hA
  let Q : H →L[ℂ] H := 1 - P
  have hQD : Q ∈ D := sub_mem (one_mem D) hPD
  have hq : IsStarProjection Q := hp.one_sub
  have hqa : Q * A⁺ = 0 := by simp [Q, sub_mul, hpa]
  have haq : A⁺ * Q = 0 := by simp [Q, mul_sub, hap]
  have hqn : Q * A⁻ = A⁻ := by simp [Q, sub_mul, hpn]
  have hnq : A⁻ * Q = A⁻ := by simp [Q, mul_sub, hnp]
  have hPAP : P * A * P = A⁺ := by
    nth_rw 1 [← CFC.posPart_sub_negPart A hS]
    simp [mul_sub, hpa, hpn, hap]
  have hQAQ : Q * A * Q = -A⁻ := by
    nth_rw 1 [← CFC.posPart_sub_negPart A hS]
    simp [mul_sub, hqa, hqn, hnq]
  have hP : A⁺ ≤ ‖A‖ • P := by
    simpa only [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hPAP] using
      CStarAlgebra.star_left_conjugate_le_norm_smul P A hS
  have hQ : A⁻ ≤ ‖A‖ • Q := by
    simpa only [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq, mul_neg, neg_mul, hQAQ,
      neg_neg, norm_neg] using CStarAlgebra.star_left_conjugate_le_norm_smul Q (-A) hS.neg
  let c : ℝ := ‖A‖ / 2
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) (by norm_num)
  let C := c • (P - Q)
  have hCb : C ∈ D := by
    change (c : ℂ) • (P - Q) ∈ D
    exact D.toStarSubalgebra.smul_mem (sub_mem hPD hQD) _
  have hCs : IsSelfAdjoint C := by
    change star (c • (P - Q)) = c • (P - Q)
    rw [star_smul, star_trivial, star_sub, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
  have hX : Commute X C := ((h P hPD hp).sub_right (h Q hQD hq)).smul_right c
  let U := c • (1 : H →L[ℂ] H)
  have hdouble (Z : H →L[ℂ] H) : ‖A‖ • Z = c • Z + c • Z := by
    rw [← add_smul, show c + c = ‖A‖ by dsimp [c]; ring]
  have hupper : U - (A - C) = (‖A‖ • P - A⁺) + A⁻ := by
    calc
      _ = U - ((A⁺ - A⁻) - C) := by rw [CFC.posPart_sub_negPart A hS]
      _ = _ := by rw [hdouble]; dsimp [U, C, Q]; simp only [smul_sub]; abel
  have hlower : (A - C) - (-U) = A⁺ + (‖A‖ • Q - A⁻) := by
    calc
      _ = ((A⁺ - A⁻) - C) - (-U) := by rw [CFC.posPart_sub_negPart A hS]
      _ = _ := by rw [hdouble]; dsimp [U, C, Q]; simp only [smul_sub]; abel
  refine ⟨C, hCb, hCs, hX, norm_le_of_order_interval hc (hS.sub hCs)
    (sub_nonneg.mp ?_) (sub_nonneg.mp ?_)⟩
  · rw [hlower]
    exact add_nonneg (CFC.posPart_nonneg A) (sub_nonneg.mpr hQ)
  · rw [hupper]
    exact add_nonneg (sub_nonneg.mpr hP) (CFC.negPart_nonneg A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
