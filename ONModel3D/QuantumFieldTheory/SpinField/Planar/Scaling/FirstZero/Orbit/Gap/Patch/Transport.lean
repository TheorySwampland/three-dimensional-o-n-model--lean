module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Patch.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Far
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Sphere

/-! Select the error at a fixed reference displacement before the
return. At nearby physical centers the change in the target is
controlled by continuity of the bare power alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation
open Collision.Ring (factor factor_pos factor_mul factor_antitone)
open Collision.Gap (power_scale)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {q : Cycle} {θ v w : Point 2} {ε b r : ℝ}

private theorem recenter (hd : 0 < Δ) (hr : 0 < r) (hε : 0 < ε)
    (hv : 0 < ‖v‖) (hv' : ‖v‖ ≤ r*2) {L B : ℝ}
    (hL : |L - factor Δ r ^ 2 * B| ≤ factor Δ r ^ 2 * (ε/2 * factor Δ 2 ^ 2))
    (hB : |B - b * powerKernel Δ 0 (r⁻¹ • v) ^ 2| ≤ ε/2 * factor Δ 2 ^ 2) :
    |L - b * powerKernel Δ 0 v ^ 2| ≤ ε * factor Δ ‖v‖ ^ 2 := by
  have hF : factor Δ r * factor Δ 2 ≤ factor Δ ‖v‖ := by
    rw [← factor_mul Δ hr zero_lt_two]
    exact factor_antitone hd hv hv'
  rw [power_scale Δ hr v,mul_pow,mul_left_comm b]
  refine (abs_sub_le _ (factor Δ r ^ 2 * B) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (factor Δ r))]
  refine (add_le_add hL (mul_le_mul_of_nonneg_left hB (sq_nonneg _))).trans ?_
  refine le_trans (b := ε * (factor Δ r * factor Δ 2) ^ 2) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (factor_pos Δ hr).le (factor_pos Δ zero_lt_two).le) hF 2) hε.le

theorem nearby_return (h : Selected ν S z μ Δ q) (ht : 0 ≠ θ)
    (hθ : reading μ 2 0 θ = b * powerKernel Δ 0 θ ^ 2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v w : Point 2,
      dist v (r • θ) < r*δ → dist v w ≤ r*δ → 0 < ‖v‖ → ‖v‖ ≤ r*2 →
      Estimate q.main ν z [0,0] [v,w] (b * powerKernel Δ 0 v ^ 2) (ε * factor Δ ‖v‖ ^ 2) := by
  have he := mul_pos (half_pos hε) (sq_pos_of_pos (factor_pos Δ zero_lt_two))
  obtain ⟨η,hη,hret⟩ := h.inner 2 ht he
  have hc : ContinuousAt (fun u => b * powerKernel Δ 0 u ^ 2) θ :=
    continuousAt_const.mul ((Collision.Gap.continuous_pair Δ θ ht).pow 2)
  obtain ⟨ρ,hρ,hb⟩ := Metric.continuousAt_iff.mp hc _ he
  let δ := min ρ (η/4)
  have hδ : 0 < δ := lt_min hρ (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hret,q.radial_pos] with r hR hr v w hv hw hpos hsize
  have hh : r*δ*4 ≤ r*η := by
    linarith only [mul_le_mul_of_nonneg_left (min_le_right ρ (η/4)) hr.le]
  have hB : |reading μ 2 0 θ - b * powerKernel Δ 0 (r⁻¹ • v) ^ 2| ≤
      ε/2 * factor Δ 2 ^ 2 := by
    rw [hθ, ← Real.dist_eq, dist_comm]
    exact (hb ((Cloud.unscale_near hr hv).trans_le (min_le_left _ _))).le
  refine ⟨r*δ,mul_pos hr hδ,?_⟩
  intro P N hi hP hN
  obtain ⟨p,rfl,hp⟩ := hP.ofFn
  obtain ⟨n,rfl,hn⟩ := hN.ofFn
  refine recenter (by linarith only [h.lower]) hr hε hpos hsize (hR p n hi ?_ ?_) hB
  · intro i
    have hx : ([0,0] : List (Point 2)).get i = 0 := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using
        ([0,0] : List (Point 2)).get_mem i
    have hd := hp i
    rw [hx] at hd
    rw [smul_zero]
    linarith only [hd,hh,mul_pos hr hδ]
  · intro i
    have hd := hn i
    have hx : [v,w].get i = v ∨ [v,w].get i = w := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using [v,w].get_mem i
    rcases hx with hx | hx <;> rw [hx] at hd
    · linarith only [hd,hv,hh,mul_pos hr hδ,dist_triangle (n i) v (r • θ)]
    rw [dist_comm v w] at hw
    linarith only [hd,hw,hv,hh,mul_pos hr hδ,dist_triangle4 (n i) w v (r • θ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
