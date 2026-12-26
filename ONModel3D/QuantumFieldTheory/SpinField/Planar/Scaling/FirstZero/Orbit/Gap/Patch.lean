module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Sphere

/-! The strict deficit at one reference displacement persists on a
relative patch along the returning radii. A smaller offset patch
also controls the difference of the two bare powers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation
open Collision.Ring (factor factor_pos)
open Collision.Gap (Setting sphere_pair power_scale)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {q : Cycle} {θ : Point 2}

private theorem tip_bounds (ht : dist θ Pole.tip < 1/128) : 1/2 < ‖θ‖ ∧ ‖θ‖ < 3/2 := by
  have hh := abs_norm_sub_norm_le θ Pole.tip
  rw [← dist_eq_norm, Pole.tip_norm, abs_le] at hh
  constructor <;> linarith only [hh.1, hh.2, ht]

private theorem patch_size (ht : dist θ Pole.tip < 1/128) {δ r : ℝ} (hr : 0 < r)
    (hd : δ ≤ 1/8) {v : Point 2} (hv : dist v (r • θ) < r * δ) :
    0 < ‖v‖ ∧ ‖v‖ ≤ r * 2 := by
  have h := abs_norm_sub_norm_le v (r • θ)
  rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_le] at h
  have hh := hv.trans_le (mul_le_mul_of_nonneg_left hd hr.le)
  constructor
  · linarith only [h.1, hh, hr, mul_lt_mul_of_pos_left (tip_bounds ht).1 hr]
  · linarith only [h.2, hh, hr, mul_lt_mul_of_pos_left (tip_bounds ht).2 hr]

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
