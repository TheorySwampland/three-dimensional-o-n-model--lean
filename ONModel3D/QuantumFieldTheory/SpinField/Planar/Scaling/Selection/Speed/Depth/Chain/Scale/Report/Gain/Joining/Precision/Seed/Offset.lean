module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity

/-! Freeze the stationary background during reverse differentiation.
An extra scalar in each selected column restores the physical
background, and disappears on summing the letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset

variable {A V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U W : A → E) (J : A → V →L[ℝ] E) (t : ℝ)

def offset (a : A) := t⁻¹ • (U a - W a)

def correct (a : A) : ℝ × V →L[ℝ] E :=
  (J a).comp (ContinuousLinearMap.snd ℝ ℝ V) +
    (ContinuousLinearMap.fst ℝ ℝ V).smulRight (offset U W t a)

theorem correct_apply (a : A) (s : ℝ) (v : V) :
    correct U W J t a (s,v) = J a v + s • offset U W t a := rfl

variable {U W t} {C K : ℝ}

theorem offset_bound (h : ∀ a, ‖U a - W a‖ ≤ K*‖t‖) (hk : 0 ≤ K) (a : A) :
    ‖offset U W t a‖ ≤ K := by
  by_cases ht : t = 0
  · simpa only [offset,ht,inv_zero,zero_smul,norm_zero] using hk
  rw [offset,norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left (h a) (by positivity)).trans_eq ?_
  rw [mul_comm K,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht),one_mul]

theorem correct_bound (hJ : ∀ a, ‖J a‖ ≤ C)
    (h : ∀ a, ‖U a - W a‖ ≤ K*‖t‖) (hk : 0 ≤ K) (a : A) :
    ‖correct U W J t a‖ ≤ C + K := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans (hJ a))
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
    (offset_bound h hk _)

theorem correct_sum [Fintype A] (he : ∑ a, U a = ∑ a, W a) (t : ℝ) (v : ℝ × V) :
    ∑ a, correct U W J t a v = ∑ a, J a v.2 := by
  rcases v with ⟨s,v⟩
  simp only [correct_apply,offset,sum_add_distrib,← smul_sum,sum_sub_distrib,he,
    sub_self,smul_zero,add_zero]

theorem restore (h : ∀ a, ‖U a - W a‖ ≤ K*‖t‖) (v : V) (a : A) :
    W a + correct U W J t a (t,v) = U a + J a v := by
  have he : t • offset U W t a = U a - W a := by
    by_cases ht : t = 0
    · rw [ht,zero_smul]
      exact (norm_le_zero_iff.mp (by simpa only [ht,norm_zero,mul_zero] using h a)).symm
    rw [offset,smul_smul,mul_inv_cancel₀ ht,one_smul]
  rw [correct_apply,he,add_comm (J a v),← add_assoc,add_comm (W a),sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
