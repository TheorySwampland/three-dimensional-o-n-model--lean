module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Diagonal
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Trace of the transition twisted by a real orthogonal transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

variable [DecidableEq I] {Q : Matrix I I ℝ}

theorem dot_preserved (hQ : Qᵀ * Q = 1) (x y : I → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

theorem det_ne (ht : t ∈ Set.Ico (0 : ℝ) 1) (hQ : Qᵀ * Q = 1) :
    (1 - t • Q).det ≠ 0 := by
  intro he
  obtain ⟨x, hx, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at h
  have hz : x ⬝ᵥ x ≠ 0 := mt dotProduct_self_eq_zero.mp hx
  have h' := congrArg (fun y => y ⬝ᵥ y) h
  simp only [smul_dotProduct, dotProduct_smul, dot_preserved hQ, smul_eq_mul] at h'
  have eq : t * t = 1 :=
    mul_right_cancel₀ hz (by rw [mul_assoc, ← h', one_mul])
  exact (lt_of_le_of_lt (mul_le_of_le_one_right ht.1 ht.2.le) ht.2).ne eq

theorem det_pos (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hQ : Qᵀ * Q = 1) :
    0 < (1 - t • Q).det := by
  let f (s : ℝ) := (1 - s • Q).det
  have h : Continuous f := (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  by_contra! hn
  have hh : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨hn, by simp [f]⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht.1.le h.continuousOn hh
  exact det_ne ⟨hs.1, hs.2.trans_lt ht.2⟩ hQ he

theorem integral_linear (ht : 0 < t) (hQ : 0 < Q.det) :
    (∫ x, pdf t 0 (Q *ᵥ x)) = Q.det⁻¹ := by
  have hq : LinearMap.det Q.toLin' ≠ 0 := by rw [LinearMap.det_toLin']; exact hQ.ne'
  have hm := Q.toLin'.continuous_of_finiteDimensional
  change (∫ x, pdf t 0 (Q.toLin' x)) = _
  rw [← integral_map hm.aemeasurable (pdf_density ht 0).continuous.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hq, LinearMap.det_toLin',
    integral_smul_measure, pdf_integral ht, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hQ), smul_eq_mul, mul_one]

theorem twist_density (t : ℝ) (Q : Matrix I I ℝ) (x : I → ℝ) :
    pdf 1 0 x * D t (Q *ᵥ x) x = pdf (1 - t ^ 2) 0 ((1 - t • Q) *ᵥ x) := by
  rw [pdf_mul_D, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [pdf, gaussianPDFReal, Pi.sub_apply, Pi.zero_apply, sub_zero]

theorem twist (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hQ : Qᵀ * Q = 1) :
    (∫ x, D t (Q *ᵥ x) x ∂ν I) = (1 - t • Q).det⁻¹ := by
  rw [(stationary I).integral]
  simp only [twist_density]
  exact integral_linear (var_pos ht) (det_pos ht hQ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
