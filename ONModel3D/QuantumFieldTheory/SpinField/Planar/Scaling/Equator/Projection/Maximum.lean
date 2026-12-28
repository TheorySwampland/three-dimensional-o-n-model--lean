module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Canonical
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith

/-!
# A maximum bound from one edge of the thermal strip

Reflection at the real-valued upper edge places two copies of the
controlled lower edge on the boundary of a double strip. The scalar
bounds may initially depend on both windows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar

open UniqueCFT.Modular Complex Filter Set
open scoped Real InnerProductSpace ComplexConjugate Topology

theorem maximum {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F Borchers.interior)
    (hc : ContinuousOn F Borchers.strip) (hb : ∃ A : ℝ, ∀ z ∈ Borchers.strip, ‖F z‖ ≤ A)
    (hu : ∀ t : ℝ, (F (t + π * I)).im = 0)
    {C : ℝ} (hl : ∀ t : ℝ, ‖F t‖ ≤ C) {z : ℂ} (hz : z ∈ Borchers.strip) : ‖F z‖ ≤ C := by
  let q := ((z.re + 1 : ℝ) : ℂ) + π * I
  have hq : q.im = π := by simp [q]
  let G (w : ℂ) := F (q - w)
  have hd' : DifferentiableOn ℂ G Borchers.interior := by
    refine hd.comp (differentiable_const q |>.sub differentiable_id).differentiableOn ?_
    intro w hw
    change 0 < (q-w).im ∧ (q-w).im < π
    rw [sub_im, hq]
    exact ⟨sub_pos.mpr hw.2, sub_lt_self _ hw.1⟩
  have hm (w : ℂ) (h₁ : 0 ≤ w.im) (h₂ : w.im ≤ π) : q - w ∈ Borchers.strip := by
    change 0 ≤ (q-w).im ∧ (q-w).im ≤ π
    rw [sub_im, hq]
    exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩
  have hc' : ContinuousOn G Borchers.punctured := hc.comp
    (continuous_const.sub continuous_id).continuousOn (fun w hw => hm _ hw.1 hw.2.1)
  have hu' (t : ℝ) (_ : t ≠ 0) : (G t).im = 0 := by
    have he := re_add_im (q - t)
    rw [sub_im, hq, ofReal_im, sub_zero] at he
    exact (congrArg (fun w => (F w).im) he.symm).trans (hu (q - t).re)
  obtain ⟨A, hb⟩ := hb
  obtain ⟨H, hD, hC, hB, hE⟩ := Strip.fill_reflection Real.pi_pos hd' hc'
    (C := A) (fun w h₁ h₂ _ => hb _ (hm _ h₁ h₂)) hu'
  have hfd : DiffContOnCl ℂ H (im ⁻¹' Ioo (-π) π) := by
    refine ⟨hD, hC.mono (closure_minimal ?_ (isClosed_Icc.preimage continuous_im))⟩
    exact preimage_mono Ioo_subset_Icc_self
  have edge (w : ℂ) (hw : w.im = π) : ‖G w‖ ≤ C := by
    have he := re_add_im (q - w)
    rw [sub_im, hq, hw, sub_self, ofReal_zero, zero_mul, add_zero] at he
    exact (congrArg (fun u => ‖F u‖) he.symm).trans_le (hl (q-w).re)
  have hm' := hm z hz.1 hz.2
  have h₀ : q - z ≠ 0 := by
    intro he
    have h := congrArg Complex.re (sub_eq_zero.mp he)
    simp [q] at h
  have he : H (q-z) = F z := by
    rw [hE _ h₀, Strip.reflect, ite_eq_left hm'.1]
    simp only [G, sub_sub_cancel]
  rw [← he]
  refine PhragmenLindelof.horizontal_strip hfd ?_ ?_ ?_
    ((neg_nonpos.mpr Real.pi_pos.le).trans hm'.1) hm'.2
  · refine ⟨0, div_pos Real.pi_pos (by linarith [Real.pi_pos]), 0,
      Asymptotics.IsBigO.of_bound (max A ‖H 0‖) ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hB w hw.1.le hw.2.le
  · intro w hw
    have hn : w.im < 0 := hw.trans_lt (neg_neg_of_pos Real.pi_pos)
    rw [hE _ (fun h => hn.ne (by rw [h, zero_im])), Strip.reflect,
      ite_eq_right (not_le.mpr hn), norm_conj]
    exact edge _ (by rw [conj_im, hw, neg_neg])
  · intro w hw
    have hn : 0 < w.im := Real.pi_pos.trans_eq hw.symm
    rw [hE _ (fun h => hn.ne (by rw [h, zero_im])), Strip.reflect, ite_eq_left hn.le]
    exact edge _ hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar
end
