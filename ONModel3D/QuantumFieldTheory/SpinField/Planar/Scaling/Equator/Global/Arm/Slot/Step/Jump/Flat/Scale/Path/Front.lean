module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Clock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The bend is the maximum of the two supporting lines. On the first
arm its value agrees exactly with the moving radial profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

variable {H p q t u y b N l : ℝ}

@[simp] theorem ray_re (t l : ℝ) : (ray t l).re = l*cos t := rfl
@[simp] theorem ray_im (t l : ℝ) : (ray t l).im = l*sin t := rfl

theorem ray_norm (t : ℝ) (hl : 0 ≤ l) : ‖ray t l‖ = l := by
  apply (sq_eq_sq₀ (norm_nonneg _) hl).mp
  rw [Complex.sq_norm,Complex.normSq_apply,ray_re,ray_im]
  nlinarith only [congrArg (l^2 * ·) (sin_sq_add_cos_sq t)]

theorem straight_profile (H t : ℝ) : Profile H (straight t) := by
  refine ⟨measurable_id.mul_const _,{(0,cot t)},fun y _ => ⟨_,Finset.mem_singleton_self _,?_⟩⟩
  simp [straight,mul_comm]

theorem bend_profile (H b N t : ℝ) : Profile H (bend b N t) := by
  have hs : Measurable (bend b N t) :=
    (measurable_id.mul_const _).max (((measurable_id.mul_const _).sub_const _).div_const _)
  let u : ℝ × ℝ := (0,cot t)
  let v : ℝ × ℝ := (- (N*sin b)/sin (t-b),cot (t-b))
  refine ⟨hs,{u,v},?_⟩
  intro y _
  rcases max_choice (y*cot t) ((y*cos (t-b) - N*sin b) / sin (t-b)) with he|he
  · refine ⟨u,by simp,?_⟩
    rw [bend,he]
    simp [u,mul_comm]
  refine ⟨v,by simp,?_⟩
  rw [bend,he]
  simp only [v,cot_eq_cos_div_sin]
  ring

theorem straight_strict {p q : ℝ} (hp : 0 < p) (hq : q < π) (hy : 0 < y) :
    StrictAntiOn (fun t => straight t y) (Icc p q) := by
  intro a ha b hb hab
  have hsa := sin_pos_of_pos_of_lt_pi (hp.trans_le ha.1) (ha.2.trans_lt hq)
  have hsb := sin_pos_of_pos_of_lt_pi (hp.trans_le hb.1) (hb.2.trans_lt hq)
  apply mul_lt_mul_of_pos_left _ hy
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,div_lt_div_iff₀ hsb hsa]
  have hh := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab)
    (by linarith only [hp,ha.1,hb.2,hq] : b-a < π)
  rw [sin_sub] at hh
  linarith only [hh]

theorem straight_motion (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ π/2) (H : ℝ) :
    Motion H p q straight := by
  have hq' := hq.trans_lt (half_lt_self pi_pos)
  refine ⟨hpq,fun t _ => straight_profile H t,?_,fun _ hy => straight_strict hp hq' hy.1⟩
  intro y _
  simp only [straight,cot_eq_cos_div_sin]
  exact continuousOn_const.mul (continuous_cos.continuousOn.div continuous_sin.continuousOn
    fun _ ht => (sin_pos_of_pos_of_lt_pi (hp.trans_le ht.1) (ht.2.trans_lt hq')).ne')

theorem straight_front (ht : t ∈ Ioo 0 π) (l : ℝ) :
    straight t (ray t l).im = (ray t l).re := by
  change l*sin t*cot t = l*cos t
  rw [cot_eq_cos_div_sin,mul_assoc,mul_div_cancel₀ _ (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']

private theorem corner_identity (b t : ℝ) :
    sin t * cos (t-b) - sin (t-b) * cos t = sin b := by
  rw [mul_comm (sin (t-b)),← sin_sub,sub_sub_cancel]

theorem outgoing_eq (h : 0 < sin (t-b)) (N y : ℝ) :
    (y*cos (t-b) - N*sin b)/sin (t-b) =
      N*cos t + (y-N*sin t)*cot (t-b) := by
  rw [cot_eq_cos_div_sin,← corner_identity b t]
  field_simp
  ring

theorem bend_front (hb : 0 < b) (ht : b < t) (hu : t < π) (hl : l ∈ Ioc 0 N) :
    bend b N t (ray t l).im = (ray t l).re := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht) ((sub_lt_self _ hb).trans hu)
  have hx := sin_pos_of_pos_of_lt_pi hb (ht.trans hu)
  have he := straight_front ⟨hb.trans ht,hu⟩ l
  unfold straight at he
  rw [bend,he]
  apply max_eq_left
  change (l*sin t*cos (t-b)-N*sin b)/sin (t-b) ≤ l*cos t
  rw [div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hl.2 hx.le,
    congrArg (l * ·) (corner_identity b t)]

theorem bend_eq_straight (hb : 0 < b) (ht : b < t) (hu : t < π)
    (hy : 0 < y) (hN : y ≤ N*sin t) : bend b N t y = straight t y := by
  let l := y/sin t
  have hs := sin_pos_of_pos_of_lt_pi (hb.trans ht) hu
  have hl : l ∈ Ioc 0 N := ⟨div_pos hy hs,(div_le_iff₀ hs).mpr hN⟩
  have he : (ray t l).im = y := div_mul_cancel₀ _ hs.ne'
  rw [← he,bend_front hb ht hu hl,straight_front ⟨hb.trans ht,hu⟩]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
