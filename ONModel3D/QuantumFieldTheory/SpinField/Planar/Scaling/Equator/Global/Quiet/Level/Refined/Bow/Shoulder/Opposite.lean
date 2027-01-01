module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A half turn has a second common tangent. Move the
initial longitude by half a turn, exchanging the two arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Latitude (widths)
open Bow.Fan (convexChart concaveChart)
open Bow.Contact (Panel)

variable {θ d β w l : ℝ}

theorem period (z : ℝ × ℝ) (d b v : ℝ) :
    cap z d (b+π+(π-v)) = cap z d (b-v) := by
  rw [show b+π+(π-v) = b-v+2*π by ring]
  ext x
  simp only [cap,disk,mem_ofPred_eq,Latitude.height,cos_add,sin_add,cos_two_pi,
    sin_two_pi,mul_zero,mul_one,sub_zero,add_zero]

theorem reverse_upper (z : ℝ × ℝ) (d b : ℝ) :
    upper z d (b+π) (b+π+π) = upper z d (b-π) b := by
  ext x
  rw [Fan.upper_add,Fan.upper_sub]
  constructor
  · rintro ⟨v,hv,hx⟩
    refine ⟨π-v,⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩,?_⟩
    rw [← period z d b (π-v),sub_sub_cancel]
    exact hx
  rintro ⟨v,hv,hx⟩
  exact ⟨π-v,⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩,by rwa [period]⟩

theorem reverse_lower (z : ℝ × ℝ) (d b : ℝ) :
    lower z d (b+π) (b+π+π) = lower z d (b-π) b := by
  ext x
  rw [Fan.lower_add,Fan.lower_sub]
  constructor
  · intro hx v hv
    rw [← period z d b v]
    exact hx _ ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  intro hx v hv
  have hi := hx (π-v) ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  rwa [← period z d b (π-v),sub_sub_cancel] at hi

theorem opposite_outer (h : Panel θ d π β w l) (b : ℝ) :
    Four θ w l (convexChart θ d b π)
      (fun r => upper (θ,r) d b (b+π)) (fun r => upper (θ,r) d (b-π) b)
      (convexChart θ d b π).finish := by
  have hs := h.scene.interval (le_refl 50000) b
  have hp := (back_pin (a := 0) (b := b) h hs (by rw [abs_zero]; exact pi_pos.le)).1
  have he : OnRay true (convexChart θ d b π).finish (b+π) := by
    intro r hr
    refine ⟨_,((h.scene.view hr).ray_bounds (b+π) (b+π)).1,?_⟩
    rw [Fan.unit_half,smul_neg]
    change -Fan.back θ d b π r • Fan.unit b = _
    rw [neg_smul]
    rfl
  obtain ⟨hy,hx⟩ := hp.upper_switch he
  simp only [reverse_upper,add_sub_cancel_right] at hx hy
  exact hp.outer_four he hx hy

theorem opposite_inner (h : Panel θ d π β w l) (b : ℝ) :
    Four θ w l (concaveChart θ d b π)
      (fun r => lower (θ,r) d b (b+π)) (fun r => lower (θ,r) d (b-π) b)
      (concaveChart θ d b π).start := by
  have hs := h.scene.intersection (le_refl 50000) b
  have hp := (front_pin (c := 0) (b := b) h hs (by rw [abs_zero]; exact pi_pos.le)).1
  have he : OnRay false (concaveChart θ d b π).start (b+π) := by
    intro r hr
    refine ⟨_,((h.scene.view hr).ray_bounds (b+π) b).1,?_⟩
    rw [Fan.unit_half,Terminal.sign,ite_eq_right (by decide : ¬false = true),neg_smul,smul_neg,neg_neg]
    rfl
  obtain ⟨hy,hx⟩ := hp.lower_switch he
  simp only [reverse_lower,add_sub_cancel_right] at hx hy
  exact hp.inner_four he hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
