module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.Edge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.Edge
import Mathlib.Analysis.Complex.Liouville

/-! Opposite positive-energy boundary orbits glue to a bounded entire function. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Set Metric Complex UniqueCFT.Diamond.Domain

theorem opposite_constant {f g : ℂ → ℂ} {B : ℝ} (hf : UpperBound f B) (hg : UpperBound g B)
    (he : ∀ t : ℝ, f t = g (-(t : ℂ))) :
    (∀ t : ℝ, f t = f 0) ∧ (∀ t : ℝ, g t = g 0) := by
  let c := max B 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  let k : ℂ := (c : ℂ)⁻¹
  have hk : k ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr hc.ne')
  have hkn : ‖k‖ = c⁻¹ := by
    change ‖(c : ℂ)⁻¹‖ = c⁻¹
    rw [norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos hc]
  have scale {h : ℂ → ℂ} (hh : UpperBound h B) : UpperBound (fun z => k*h z) 1 := by
    refine ⟨hh.hol.const_mul _,hh.cont.const_mul _,fun z hz => ?_⟩
    rw [norm_mul,hkn]
    exact (mul_le_mul_of_nonneg_left ((hh.bound z hz).trans (le_max_left _ _))
      (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_cancel₀ hc.ne')
  let F (z : ℂ) := if 0 ≤ z.im then k*f z else k*g (-z)
  have hd : Differentiable ℂ F := by
    intro z
    have hz : z ∈ ball (0 : ℂ) (‖z‖+1) := by simp [mem_ball]
    exact (glue_hol (scale hf) (scale hg) (fun t _ => congrArg (k * ·) (he t))).differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hB : Bornology.IsBounded (range F) := by
    apply (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
    rintro _ ⟨z,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    change ‖if 0 ≤ z.im then k*f z else k*g (-z)‖ ≤ 1
    split_ifs with hz
    · exact (scale hf).bound z hz
    · apply (scale hg).bound
      rw [neg_im]
      exact neg_nonneg.mpr (not_le.mp hz).le
  have hfirst (t : ℝ) : f t = f 0 := by
    apply mul_left_cancel₀ hk
    simpa [F] using hd.apply_eq_apply_of_bounded hB (t : ℂ) (0 : ℂ)
  refine ⟨hfirst,fun t => ?_⟩
  calc
    g t = f (-t : ℝ) := by simpa only [ofReal_neg,neg_neg] using (he (-t)).symm
    _ = f 0 := hfirst (-t)
    _ = g 0 := by simpa only [ofReal_zero,neg_zero] using he 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
