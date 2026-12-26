module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Sphere

/-! The strict deficit at one reference displacement persists on a
relative patch along the returning radii. Both offsets remain in
the same comparison region, and the distant leg stays positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation
open Collision.Ring (factor factor_pos)
open Collision.Gap (Setting sphere_pair power_scale)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {q : Cycle} {θ : Point 2}

private theorem tip_bounds (ht : dist θ Pole.tip < 1/128) : 1/2 < ‖θ‖ ∧ ‖θ‖ < 3/2 := by
  have hh := abs_norm_sub_norm_le θ Pole.tip
  rw [← dist_eq_norm, Pole.tip_norm, abs_le] at hh
  constructor <;> linarith only [hh.1, hh.2, ht]

theorem patch_size_at (ht : dist θ Pole.tip < 1/128) {δ r : ℝ} (hr : 0 < r)
    (hd : δ ≤ 1/8) {v : Point 2} (hv : dist v (r • θ) < r * δ) :
    r/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2*r := by
  have hθ : 3/4 < ‖θ‖ := by
    have hh := norm_sub_norm_le Pole.tip θ
    rw [← dist_eq_norm, dist_comm, Pole.tip_norm] at hh
    linarith only [hh,ht]
  have h := abs_norm_sub_norm_le v (r • θ)
  rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_le] at h
  have hh := hv.trans_le (mul_le_mul_of_nonneg_left hd hr.le)
  constructor
  · linarith only [h.1, hh, hr, mul_lt_mul_of_pos_left hθ hr]
  · linarith only [h.2, hh, hr, mul_lt_mul_of_pos_left (tip_bounds ht).2 hr]

private theorem patch_size (ht : dist θ Pole.tip < 1/128) {δ r : ℝ} (hr : 0 < r)
    (hd : δ ≤ 1/8) {v : Point 2} (hv : dist v (r • θ) < r * δ) :
    0 < ‖v‖ ∧ ‖v‖ ≤ r * 2 := by
  have hs := patch_size_at ht hr hd hv
  exact ⟨(half_pos hr).trans_le hs.1, hs.2.trans_eq (mul_comm ..)⟩

private theorem tip_near (h : SelectedAt ν S z μ Γ q) :
    ∀ᶠ w : Point 2 in 𝓝 0, 1/16 ≤ Γ.kernel w Pole.tip := by
  have hid : Tendsto id (𝓝 (0 : Point 2)) (𝓝 0) := tendsto_id
  have ht : Tendsto (fun w => Γ.kernel w Pole.tip) (𝓝 0) (𝓝 (Γ.kernel 0 Pole.tip)) :=
    (h.control.continuous (radius_pos (sub_ne_zero.mpr Pole.tip_ne_zero.symm))).tendsto.comp
      ((radius_continuous.tendsto _).comp (hid.sub_const Pole.tip))
  rw [h.tip] at ht
  exact ht.eventually_const_le (by norm_num)

theorem patch_control_at (h : SelectedAt ν S z μ Γ q) {θ : Point 2} {b : ℝ}
    (ht : dist θ Pole.tip < 1/128) (hb : b < 2)
    (hθ : reading μ 2 0 θ = b * Γ.kernel 0 θ ^ 2) :
    ∃ α δ : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ),
      ∀ v : Point 2, dist v (r • θ) < r*δ → ∀ w ∈ (Collision.Gap.patchAt Γ v ‖v‖ α).region,
        Estimate q.main ν z [0,0] [v,w] (b * Γ.kernel 0 v ^ 2)
          ((2-b)/96 * Γ.kernel 0 v ^ 2) ∧
        |Γ.kernel 0 w - Γ.kernel 0 v| ≤ (2-b)/96 * Γ.kernel 0 v ∧
        Γ.kernel 0 w ≤ 16 * Γ.kernel 0 v ∧ 1/16 ≤ Γ.kernel w Pole.tip := by
  have hne : 0 ≠ θ := (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans (tip_bounds ht).1)).symm
  have he : 0 < (2-b)/96 := by linarith only [hb]
  obtain ⟨η,hη,hret⟩ := nearby_return_at h hne hθ he
  obtain ⟨ρ,hρ,hnear⟩ := Metric.mem_nhds_iff.mp (tip_near h)
  let α := min (1/8) (η/16)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ η/16 := min_le_right ..
  refine ⟨α,min (1/8) (η/4),hα,min_le_left ..,by positivity,?_⟩
  filter_upwards [q.radial_pos,q.radial_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/32),
    q.radial_zero.eventually_lt_const (show 0 < ρ/4 by positivity),hret]
    with r hr hr' hs hR v hv w hw
  change r ≤ 1/32 at hr'
  change r < ρ/4 at hs
  have hsize := patch_size_at ht hr (min_le_left ..) hv
  have hset : Setting Pole.tip v ‖v‖ α :=
    ⟨Pole.tip_norm,rfl,(half_pos hr).trans_le hsize.1,
      by linarith only [hsize.2,hr'],hα,min_le_left ..⟩
  have hv' : dist v (r • θ) < r*η/4 := by
    rw [mul_div_assoc]
    exact hv.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hr.le)
  have hw' : dist w (r • θ) < r*η := by
    have hd := (hset.dist_v_at hw).2
    rw [dist_comm] at hd
    linarith only [dist_triangle w v (r • θ),hv',hd,mul_pos hr hη,
      mul_le_mul_of_nonneg_left hsize.2 hα.le,mul_le_mul_of_nonneg_left hα' hr.le]
  obtain ⟨hest,hdiff,hmax⟩ := hR v w (by linarith only [hv',mul_pos hr hη]) hw'
  refine ⟨hest,hdiff,hmax,hnear (Metric.mem_ball.mpr ?_)⟩
  rw [dist_zero_right]
  linarith only [hs,hsize.2,(hset.norm_w_at hw).2]

theorem patch_control (h : Selected ν S z μ Δ q) {θ : Point 2} {b : ℝ}
    (ht : dist θ Pole.tip < 1/128) (hb : b < 2)
    (hθ : reading μ 2 0 θ = b * powerKernel Δ 0 θ ^ 2) :
    ∃ α δ : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ),
      ∀ v : Point 2, dist v (r • θ) < r*δ → ∀ w ∈ (Collision.Gap.patch Δ v ‖v‖ α).region,
        Estimate q.main ν z [0,0] [v,w] (b * powerKernel Δ 0 v ^ 2)
          ((2-b)/96 * factor Δ ‖v‖ ^ 2) ∧
        |powerKernel Δ 0 w - powerKernel Δ 0 v| ≤ (2-b)/96 * factor Δ ‖v‖ := by
  have hne : 0 ≠ θ := (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans (tip_bounds ht).1)).symm
  have he : 0 < (2-b)/96 := by linarith only [hb]
  obtain ⟨η,hη,hret⟩ := nearby_return h hne hθ he
  obtain ⟨ρ,hρ,hpair⟩ := sphere_pair Δ he
  let α := min (1/8) (min (η/4) (ρ/4))
  have hα : 0 < α := by unfold α; positivity
  have h₁ : α ≤ η/4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : α ≤ ρ/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨α,min η (1/8),hα,min_le_left _ _,lt_min hη (by norm_num),?_⟩
  filter_upwards [q.radial_pos, q.radial_zero.eventually_le_const
    (by norm_num : (0:ℝ) < 1/32), hret] with r hr hr' hR v hv w hw
  have hs := patch_size ht hr (min_le_right _ _) hv
  have hv' : dist v (r • θ) < r*η :=
    hv.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le)
  have hset : Setting Pole.tip v ‖v‖ α :=
    ⟨Pole.tip_norm,rfl,hs.1,hs.2.trans (by change r ≤ 1/32 at hr'; linarith only [hr']),
      hα,min_le_left _ _⟩
  constructor
  · refine hR _ _ hv' ((hset.dist_v hw).2.trans ?_) hs.1 hs.2
    linarith only [mul_le_mul_of_nonneg_left hs.2 hα.le,mul_le_mul_of_nonneg_left h₁ hr.le]
  · rw [power_scale Δ hs.1 w,power_scale Δ hs.1 v,← mul_sub,
      abs_mul,abs_of_pos (factor_pos Δ hs.1),mul_comm ((2-b)/96)]
    exact mul_le_mul_of_nonneg_left
      (hpair _ _ hset.unit_scale ((hset.patch_scale hw).trans_lt
        (by linarith only [h₂,hρ]))) (factor_pos Δ hs.1).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
