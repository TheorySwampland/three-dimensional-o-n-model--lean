module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Conditional
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A centered perturbation of the exterior state changes the four relative
entropies by a quadratic error. Only the negative part of the conditional
form is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}

private theorem tilted {Y : H →L[ℂ] H} (h : Affine M Ω F) (hΩ : ‖Ω‖ = 1)
    (hy : Y ∈ M.commutant) (hs : star Y = Y) (he : expect Ω Y = 0)
    (hn : ‖Y‖ ≤ δ) (hd : δ ≤ 1) :
    ∃ Z ∈ M.commutant, F (Z Ω) - F Ω = response F Ω (Y Ω) ∧ reading M (Z Ω) Ω ≤ 2*δ^2 := by
  let Z := CFC.sqrt (1+Y)
  have hz : star Z * Z = 1+Y := by
    rw [show Z = CFC.sqrt (1+Y) from rfl,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (Row.positive_one hs (hn.trans hd))
  have hm : Z ∈ M.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => ?_
    have hh : Commute a (1+Y) :=
      VonNeumannAlgebra.mem_commutant_iff.mp (add_mem (one_mem _) hy) _ ha
    exact (hh.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  have hu : ‖Z Ω‖ = 1 := by
    have ht := Blend.square Z Ω
    rw [hz,map_add,Row.unit_expect hΩ,he,add_zero] at ht
    have hh := congrArg Complex.re ht
    rw [Complex.one_re,Complex.ofReal_re] at hh
    nlinarith only [hh,norm_nonneg (Z Ω)]
  refine ⟨Z,hm,?_,?_⟩
  · rw [← Local.response_square h hm,hz,add_apply,one_apply_eq_self,
      Row.add h (Row.origin M Ω) ⟨_,hy,rfl⟩,Row.vacuum h,add_sub_cancel_left]
  have ha := (Corner.Approx.prepared hΩ hm).finite
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  rw [Read.Mix.direction_unit hu] at ha
  rw [Corner.Mix.reading_unit hu]
  refine (Corner.Linear.quadratic (s := δ) hu hΩ ha ?_).trans ?_
  · intro a ha
    rw [Blend.acted hm ha,hz,add_mul,one_mul,map_add,Complex.add_re,add_sub_cancel_left,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hy _ ha,expect_apply,
      mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((Y.le_of_opNorm_le hn Ω).trans_eq (by rw [hΩ,mul_one])) (norm_nonneg _)
  have hl : -Real.log (1/2) ≤ 1 := by
    rw [one_div,Real.log_inv,neg_neg]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) hl

theorem lower (hΩ : ‖Ω‖ = 1) (hi : join (join D A) B ≤ M)
    (h : Affine M Ω (fee D A B Ω)) (Y : Row.self M.commutant)
    (he : expect Ω Y.val = 0) (hn : ‖Y‖ ≤ δ) (hd : δ ≤ 1) :
    -2*δ^2 ≤ fee D A B Ω Ω + Row.line h Y := by
  obtain ⟨Z,hZ,hz,hr⟩ := tilted h hΩ Y.property.1 Y.property.2 he hn hd
  have hv := Corner.Approx.prepared hΩ hZ
  have hk := (reading_mono hv hΩ hi).trans hr
  have hm := reading_mono (hv.mono hΩ ((le_join_left ..).trans hi)) hΩ (le_join_left D A)
  change _ ≤ _ + response (fee D A B Ω) Ω (Y.val Ω)
  rw [← hz,← add_sub_assoc,add_sub_cancel_left]
  unfold fee Form.conditional
  have h₀ : 0 ≤ Form.information D A B (Z Ω) := by unfold Form.information; positivity
  linarith only [h₀,hk,hm,reading_nonneg (join D B) (Z Ω) hΩ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
