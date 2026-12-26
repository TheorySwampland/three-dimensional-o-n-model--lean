module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Patch.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.General

/-! The test patch stays at a fixed fraction of the short distance.
The response has a linear term bounded below by the two-cluster
deficit. Its cost has the square of the dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Collision.Gap (Setting penalty deficit_nonneg penalty_nonneg contrast lower)
open Collision.Ring (factor factor_pos)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {Γ : Ring.Gauge} {v y : Point 2} {u α C M t b : ℝ}

theorem field_nonneg_at (hs : Setting y v u α) (h : SampleAt ν S z μ Γ U) :
    0 ≤ field U ν z v y :=
  ge_of_tendsto (tendsto_deficit_at hs h) (Eventually.of_forall fun _ =>
    deficit_nonneg h.free _ _ (Cloud.cube_prob ..).1 (Cloud.cube_prob ..).1
      (Cloud.cube_prob ..).1 (Cloud.cube_prob ..).1)

theorem price_at (hs : Setting y v u α) (h : SampleAt ν S z μ Γ U)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Ring.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M * t ≤ 1/8) (hb : b < 2) {f V : ℝ}
    (hf : 0 < f) (hlo : f/4 ≤ Γ.kernel 0 v) (hhi : Γ.kernel 0 v ≤ f)
    (hV : Γ.rate (α*u) ≤ V*f) (hp : ∀ w ∈ (Collision.Gap.patchAt Γ v u α).region,
      Estimate U ν z [0,0] [v,w] (b * Γ.kernel 0 v ^ 2) ((2-b)/96 * f ^ 2) ∧
      |Γ.kernel 0 w - Γ.kernel 0 v| ≤ (2-b)/96 * f ∧ Γ.kernel 0 w ≤ 16*f ∧
      1/16 ≤ Γ.kernel w y) :
    t * ((2-b)/32) * f ^ 2 ≤
      512 * V * f * field U ν z v y + (256 * (penalty M * Γ.rate 1) * V^2 + 512) * t^2 * f^2 := by
  obtain ⟨i,w,hw,hi,he⟩ := retained_at hs h hC hr hc ht hsmall
  obtain ⟨hest,hclose,h₀w,hwy⟩ := hp w hw
  have hv : v ≠ w := dist_pos.mp ((half_pos hs.mul_pos).trans_le (hs.dist_v_at hw).1)
  have hy : y ≠ w := (dist_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (hs.dist_y_at hw).1)).symm
  have h₀ : 0 ≠ w := (norm_pos_iff.mp ((half_pos hs.pos).trans_le (hs.norm_w_at hw).1)).symm
  have hvw : Γ.kernel v w ≤ 16 * Γ.rate (α*u) := by
    have hd := (hs.dist_v_at hw).1
    rw [dist_eq_norm] at hd
    refine (h.control.dom (radius_pos (sub_ne_zero.mpr hv))).trans ?_
    refine (h.control.anti (div_pos hs.mul_pos (by norm_num : (0:ℝ) < 4)) ?_).trans
      (h.control.quarter hs.mul_pos)
    exact (show α*u/4 ≤ α*u/2 by linarith only [hs.mul_pos]).trans (hd.trans (norm_le_radius _))
  have hε : 0 ≤ (2-b)/96 * f ^ 2 := mul_nonneg
    (div_nonneg (sub_nonneg.mpr hb.le) (by norm_num)) (sq_nonneg _)
  obtain ⟨m,hm,hD⟩ := moving_patch_at hs h hi hw hest hε
  have hwv := moving_pair_at h hi hv
  have hwy' := moving_pair_at h hi hy
  have hxw := moving_pair_at h hi h₀
  rw [← h.joint_pair hy,
    joint_comm_on U h.toSeparatedBound (by simp [List.Disjoint,hy]),
    h.joint_pair hy.symm] at hwy'
  have hc' : ContinuousAt (Γ.kernel v) w :=
    (h.control.continuous (radius_pos (sub_ne_zero.mpr hv))).comp
      (f := fun x : Point 2 => Critical.Interaction.radius (v-x)) (x := w)
      (radius_continuous.comp (continuous_const.sub continuous_id)).continuousAt
  have hk := hc'.tendsto.comp hi
  have hd := tendsto_deficit_at hs h
  have hineq := le_of_tendsto_of_tendsto ((hD.const_mul t).mul hwy')
    (((hk.mul (hd.add_const (penalty M * Γ.rate 1 * t^2 * Γ.rate (α*u)))).add (hd.mul hwv)).add
      (((hxw.pow 2).const_mul (2*t^2)).mul hwy')) he
  have hm' := contrast hf hb hlo hhi hclose hm
  refine lower hf ht hwy (Ring.Control.kernel_pos Γ h₀).le h₀w (hs.kernel_pos_at hw).le hvw hV
    (field_nonneg_at hs h) (mul_nonneg (penalty_nonneg M) (Γ.pos zero_lt_one).le) ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' ht.le)
    (by linarith only [hwy])).trans (hineq.trans_eq (by ring))

theorem field_nonneg (hs : Setting y v u α) (h : Sample ν S z μ Δ U) :
    0 ≤ field U ν z v y :=
  field_nonneg_at hs h.general

theorem price (hs : Setting y v u α) (h : Sample ν S z μ Δ U)
    (hc : Ring.Capacity ν z Δ 256 M) (ht : 0 < t) (hsmall : M * t ≤ 1/8)
    (hb : b < 2) (hp : ∀ w ∈ (Collision.Gap.patch Δ v u α).region,
      Estimate U ν z [0,0] [v,w] (b * powerKernel Δ 0 v ^ 2)
        ((2-b)/96 * factor Δ u ^ 2) ∧
      |powerKernel Δ 0 w - powerKernel Δ 0 v| ≤ (2-b)/96 * factor Δ u) :
    t * ((2-b)/32) * factor Δ u ^ 2 ≤
      512 * α⁻¹^2 * factor Δ u * field U ν z v y +
        (256 * penalty M * (α⁻¹^2)^2 + 512) * t^2 * factor Δ u ^ 2 := by
  obtain ⟨hlo,hhi⟩ := hs.power_v h.lower h.upper
  have hr : (Ring.homogeneous Δ).Comparable (α*u) 256 :=
    Ring.Gauge.Comparable.mono (h.toRegular.comparable hs.mul_pos) (by norm_num)
  have he := price_at hs h.general le_rfl hr hc.general ht hsmall hb
    (factor_pos Δ hs.pos) hlo hhi (hs.scaled h.lower h.upper) (by
      intro w hw
      obtain ⟨_,h₀w,hwy⟩ := hs.bare h.lower h.upper hw
      exact ⟨(hp w hw).1,(hp w hw).2,h₀w.2,hwy.1⟩)
  rw [show (Ring.homogeneous Δ).rate 1 = 1 from Real.one_rpow _,mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
