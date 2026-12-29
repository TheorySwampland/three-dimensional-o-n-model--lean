module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Derivative.Fall
import UniqueCFT.Entropy.Loop.Fillet.Curve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Evaluate the radius and turn derivatives on each analytic wing.
Both expressions use the normal angle clamped at the plateau. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Set Real Filter
open UniqueCFT.Entropy.Sweep.Shoulder (drop rise)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet

variable {r s X L t x : ℝ}

private theorem normal_cos (s x : ℝ) (hL : L ∈ Icc (0:ℝ) (1/2)) :
    0 < cos (normal s L x) := by
  have ht := phase_mem hL s 0 x
  exact (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ⟨ht.1,ht.2.trans hL.2⟩)

theorem corner_deriv (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2)) (x : ℝ) :
    HasDerivAt (fun v => corner v L x) (radial s L x) s := by
  have hl := Ioc_subset_Icc_self hL
  by_cases hx : x ≤ 0
  · simp only [corner,ite_eq_left hx,fall,sub_neg_eq_add,rise]
    have hc := normal_cos s x hl
    have hd := fall_deriv (hasDerivAt_id s) (((hasDerivAt_id s).mul_const (sin L)).const_add x)
      hs hc (normal_coord hs hx)
    apply (((hasDerivAt_id s).mul_const (1-cos L)).sub hd).congr_deriv
    rw [radial,cos_sub]
    field_simp
    ring
  have he : normal s L x = L :=
    phase_right hs hl (by simpa using (not_le.mp hx).le)
  simp only [corner,ite_eq_right hx,radial,he,sub_self,cos_zero,sub_self,zero_div]
  exact hasDerivAt_const _ _

theorem wing_deriv (hr : 0 < r) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Ioo 0 L) (hx : x ≤ jointX X L (L-t)) :
    HasDerivAt (fun v => wing r X L (L-v) x) (speed r X L t x) t := by
  have ha := turn_range hL (Ioo_subset_Icc_self ht)
  have hc := normal_cos r (x-jointX X L (L-t)) ha
  have hd := (hasDerivAt_id t).const_sub L
  have hs := hd.sin
  have hv := (((hs.sub_const (sin L)).const_mul X).sub (hs.const_mul r)).const_sub x
  have he : max 0 (x - (jointX X L (L-t) - r*sin (L-t))) =
      r * sin (normal r (L-t) (x - jointX X L (L-t))) := by
    rw [← normal_coord hr (sub_nonpos.mpr hx),sub_sub_eq_add_sub]
    congr 1
    ring
  have hg := fall_deriv (hasDerivAt_const t r) hv hr hc he
  have hf := ((hd.cos.sub_const (cos L)).const_mul X).add
    ((hd.cos.const_sub 1).const_mul r)
  apply (hf.sub hg).congr_deriv
  simp only [speed,id_eq,sin_sub]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
