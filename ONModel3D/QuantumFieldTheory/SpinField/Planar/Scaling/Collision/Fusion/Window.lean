module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
public import NonzeroQFT.RegularityNativeMirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import NonzeroQFT.RegularityMoment

/-! A smooth plateau on a cube gives both lattice weights and shrinking
unit-mass continuum probes. Reflect the profile explicitly so the second
weight is its exact mirror even for a bump with no coordinate symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint IsUnitBumpAt coordinateFieldMirror coordinateFieldMirror_reflect_isometry
   shiftProbe)
open scoped Topology

/-- The norm on the product of three axes is the sup norm. -/
def bump : ContDiffBump (0 : Point 2) := ⟨5 / 2, 3, by norm_num, by norm_num⟩

def mass : ℝ := ∫ x, bump x

theorem mass_pos : 0 < mass := bump.integral_pos

def weight (r : ℕ) (x : Site) : ℝ :=
  (r : ℝ)⁻¹ ^ 3 * bump (latticePoint (r : ℝ)⁻¹ x)

theorem weight_window {r : ℕ} (hr : 0 < r) : Window r (weight r) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn (x : Site) : ‖latticePoint (r : ℝ)⁻¹ x‖ = (r : ℝ)⁻¹ * ‖x‖ :=
    norm_sample_site ⟨_, inv_pos.mpr hp⟩ _
  refine ⟨fun x => mul_nonneg (by positivity) (bump.nonneg' _), ?_, ?_, ?_⟩
  · intro x hx
    have hb : latticePoint (r : ℝ)⁻¹ x ∈ Metric.closedBall 0 bump.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, hn, inv_mul_le_iff₀ hp]
      refine (mem_box_norm.mp hx).trans ?_
      change ((5 * r / 2 : ℕ) : ℝ) ≤ r * (5 / 2 : ℝ)
      have h : ((5 * r / 2 : ℕ) : ℝ) * 2 ≤ 5 * (r : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (5 * r) 2
      linarith
    rw [weight, bump.one_of_mem_closedBall hb, mul_one]
  · intro x hx
    have hb : bump.rOut ≤ dist (latticePoint (r : ℝ)⁻¹ x) 0 := by
      rw [dist_zero_right, hn, le_inv_mul_iff₀ hp]
      have h := le_of_not_ge (mt mem_box_norm.mpr hx)
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm] at h
      exact h
    rw [weight, bump.zero_of_le_dist hb, mul_zero]
  · intro x
    exact mul_le_of_le_one_right (by positivity) bump.le_one

def profile : RealTest :=
  bump.hasCompactSupport_normed.toSchwartzMap (bump.contDiff_normed (μ := volume))

theorem profile_unit : IsUnitBumpAt profile 0 3 := by
  refine ⟨bump.nonneg_normed, bump.integral_normed, ?_⟩
  change Function.support (bump.normed volume) ⊆ _
  rw [bump.support_normed_eq]
  exact Metric.ball_subset_closedBall

/-- With mesh 1/(4R) and R/r = 2ᵈ, the inner box has width 1/(4·2ᵈ). -/
def zoom (d : ℕ) : Spacing := ⟨4 * (2 : ℝ)^d, mul_pos (by norm_num) (by positivity)⟩

def target : Point 2 := Pi.single 0 1

theorem target_ne_zero : target ≠ 0 := by
  intro h
  simpa [target] using congrFun h 0

def near (d : ℕ) : RealTest := Radial.density (zoom d) profile

def far (d : ℕ) : RealTest := shiftProbe target ((coordinateFieldMirror 0).reflectTest (near d))

theorem near_apply (d : ℕ) (y : Point 2) :
    near d y = (zoom d).val ^ 3 * (bump ((zoom d).val • y) / mass) := rfl

theorem far_apply (d : ℕ) (y : Point 2) :
    far d y = near d ((coordinateFieldMirror 0).reflect (y - target)) := rfl

theorem near_unit (d : ℕ) : IsUnitBumpAt (near d) 0 ((zoom d).val⁻¹ * 3) := by
  apply Radial.density_bump
  rw [smul_zero]
  exact profile_unit

theorem far_unit (d : ℕ) : IsUnitBumpAt (far d) target ((zoom d).val⁻¹ * 3) := by
  simpa only [far, map_zero, zero_add] using
    ((near_unit d).reflect_of_isometry (coordinateFieldMirror_reflect_isometry 0)).shift target

theorem zoom_tendsto : Tendsto (fun d => (zoom d).val) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop (by norm_num)

private theorem concentrates {f : ℕ → RealTest} {x : Point 2}
    (hf : ∀ d, IsUnitBumpAt (f d) x ((zoom d).val⁻¹ * 3)) : Concentrates f x := by
  refine ⟨fun d => ⟨(hf d).hasCompactSupport, (hf d).nonneg, (hf d).mass⟩, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp (radius_continuous.continuousAt
    (x := 0)) ε hε
  have ht : Tendsto (fun d => (zoom d).val⁻¹ * 3) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using (tendsto_inv_atTop_zero.comp zoom_tendsto).mul_const 3
  filter_upwards [ht.eventually_lt_const hδ] with d hd y hy
  have h : y ∈ Metric.closedBall x ((zoom d).val⁻¹ * 3) :=
    closure_minimal (hf d).support Metric.isClosed_closedBall hy
  have hdist : dist (y - x) 0 < δ := by
    rw [dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_closedBall.mp h).trans_lt hd
  have he := hsmall hdist
  rw [show radius 0 = 0 by simp [radius], Real.dist_eq, sub_zero, abs_lt] at he
  exact he.2

theorem near_concentrates : Concentrates near 0 := concentrates near_unit

theorem far_concentrates : Concentrates far target := concentrates far_unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
end
