module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Definition
public import UniqueCFT.Entropy.Loop.Fillet.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rounded corner is the lower envelope of the support lines.
Each horizontal coordinate has an attaining direction, including on
both outer rays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet

variable {r X a L θ x t : ℝ}

private theorem circle_form (r L x θ u : ℝ) :
    sin θ*x + cos θ*(rise r L - r*(1-cos u)) - rise r (L-θ) =
      sin θ*(x+r*sin L-r*sin u) + r*(cos (θ-u)-1) := by
  simp only [rise,cos_sub]
  ring

private theorem on_left (hr : 0 < r) (hL : L ∈ Ioc (0:ℝ) (1/2)) (hx : x ≤ 0) :
    (∀ θ ∈ Icc 0 L, sin θ*x+cos θ*corner r L x ≤ rise r (L-θ)) ∧
    ∃ u ∈ Icc 0 L, sin u*x+cos u*corner r L x = rise r (L-u) := by
  let u := phase r 0 L x
  have hm : u ∈ Icc 0 L := phase_mem ⟨hL.1.le,hL.2⟩ _ _ _
  have hc : 0 ≤ cos u := (by norm_num : (0:ℝ) ≤ 1/2).trans
    (cos_lower ⟨hm.1,hm.2.trans hL.2⟩)
  have hw : max 0 (x+r*sin L) = r*sin u ∧ (sin u = 0 ∨ x+r*sin L = r*sin u) := by
    by_cases ht : x ≤ -((r+0)*sin L)
    · rw [show u = 0 from phase_left hr ht,sin_zero,mul_zero,
        max_eq_left (by linarith only [ht] : x+r*sin L ≤ 0)]
      exact ⟨rfl,.inl rfl⟩
    have he : coord r 0 L x ∈ Icc 0 (r*sin L) := by
      unfold coord
      exact ⟨by linarith only [ht],by linarith only [hx]⟩
    have hu : r*sin u = x+r*sin L := by simpa [coord] using phase_arc hr he
    rw [hu,max_eq_right (by linarith only [ht] : 0 ≤ x+r*sin L)]
    exact ⟨rfl,.inr rfl⟩
  rw [corner,ite_eq_left hx,fall,sub_neg_eq_add,hw.1,drop_sin hr hc]
  constructor
  · intro θ hθ
    rw [← sub_nonpos,circle_form]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (angle_sin ⟨hθ.1,hθ.2.trans hL.2⟩) (sub_nonpos.mpr (hw.1 ▸ le_max_right _ _)))
      (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (cos_le_one _)))
  refine ⟨u,hm,sub_eq_zero.mp ?_⟩
  rw [circle_form,sub_self,cos_zero,sub_self,mul_zero,add_zero]
  exact mul_eq_zero.mpr (hw.2.imp_right sub_eq_zero.mpr)

private theorem on_right (hr : 0 < r) (hL : L ∈ Ioc (0:ℝ) (1/2)) (hx : 0 < x) :
    (∀ θ ∈ Icc 0 L, sin θ*x+cos θ*corner r L x ≤ rise r (L-θ)) ∧
    ∃ u ∈ Icc 0 L, sin u*x+cos u*corner r L x = rise r (L-u) := by
  have hc : 0 < cos L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (cos_lower ⟨hL.1.le,hL.2⟩)
  have he (θ : ℝ) : sin θ*x + cos θ*corner r L x = x*sin (θ-L)/cos L := by
    rw [corner,ite_eq_right hx.not_ge,sin_sub,tan_eq_sin_div_cos]
    field_simp
    ring
  constructor
  · intro θ hθ
    rw [he]
    have hu : L-θ ∈ Icc 0 (1/2:ℝ) :=
      ⟨sub_nonneg.mpr hθ.2,(sub_le_self _ hθ.1).trans hL.2⟩
    have hs : sin (θ-L) ≤ 0 := by rw [← neg_sub L θ,sin_neg]; exact neg_nonpos.mpr (angle_sin hu)
    exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx.le hs) hc.le).trans (rise_nonneg hr.le _)
  exact ⟨L,⟨hL.1.le,le_rfl⟩,by rw [he]; simp [rise]⟩

theorem corner_test (hr : 0 < r) (hL : L ∈ Ioc (0:ℝ) (1/2)) (x y : ℝ) :
    y < corner r L x ↔ ∀ θ ∈ Icc 0 L, sin θ*x+cos θ*y < rise r (L-θ) := by
  obtain ⟨hs,u,hu,ht⟩ := (le_or_gt x 0).elim (on_left hr hL) (on_right hr hL)
  have hc (v : ℝ) (hv : v ∈ Icc 0 L) : 0 < cos v :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (cos_lower ⟨hv.1,hv.2.trans hL.2⟩)
  constructor
  · intro hy θ hθ
    exact (add_lt_add_right (mul_lt_mul_of_pos_left hy (hc _ hθ)) _).trans_le (hs θ hθ)
  intro h
  have h' := h _ hu
  rw [← ht,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (hc _ hu)] at h'
  exact h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
