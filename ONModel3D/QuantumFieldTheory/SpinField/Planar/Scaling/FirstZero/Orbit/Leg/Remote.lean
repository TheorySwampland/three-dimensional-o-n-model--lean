module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Filter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Triangular

/-! The folded comparison applies uniformly to the remote source on
the selected return. Its triangular inversion needs only the absolute
two-point bound on the single leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Pole (tip unit_tip sum total far_admits)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {q : Cycle}

theorem remote_compare (h : Selected ν S z μ Δ q) (k : ℕ) :
    Tendsto (fun a : Point 2 × ℝ =>
      sum Δ (fun j => far q.main ν z Δ j a.1 a.2) (fun j => Leg.pure q.main ν z Δ j a.2) k -
        total Δ (unitReading μ) k * leg q.main ν z Δ tip a.1) (outside q) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := max 1 |total Δ (unitReading μ) k|
  obtain ⟨t,ht,hT⟩ := Leg.compare (unit_tip Δ) h.toSample
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by omega : 4 ≤ k+4)
    (le_max_left 1 _ : 1 ≤ M) (half_pos hε)
  obtain ⟨ρ,hρ,hr⟩ := hT 1 zero_lt_one
  have hv : ∀ᶠ v : Point 2 in 𝓝[≠] 0, 0 < ‖v‖ ∧ ‖v‖ ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)]
      with v hv hv'
    exact ⟨norm_pos_iff.mpr hv,(dist_zero_right v).symm.trans_le (Metric.mem_ball.mp hv').le⟩
  filter_upwards [(outside_fst q).eventually hv,
    (outside_snd q).eventually (far_source h k (le_max_right ..) ht),
    (outside_snd_atTop q).eventually (eventually_ge_atTop (2:ℝ))] with a h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,← far_packet q.main h.toRegular h.grid _ _ (by linarith only [h₃])]
  exact (hr (far_admits k le_rfl h₃) h₂ h₁.1 h₁.2).trans_lt (half_lt_self hε)

theorem far_compare (h : Selected ν S z μ Δ q) (k : ℕ) :
    Tendsto (fun a : Point 2 × ℝ =>
      far q.main ν z Δ k a.1 a.2 - unitReading μ (k+1) * leg q.main ν z Δ tip a.1)
      (outside q) (𝓝 0) := by
  refine Pole.triangular (L := outside q) (Δ := Δ)
    (a := fun x j => far q.main ν z Δ j x.1 x.2)
    (c := fun x j => Leg.pure q.main ν z Δ j x.2) (g := fun x => leg q.main ν z Δ tip x.1)
    h.toSample.unit_zero (fun j => (tendsto_pure h j).comp (outside_snd q)) ?_
    (remote_compare h) k
  filter_upwards [(outside_fst q).eventually self_mem_nhdsWithin] with x hx
  obtain ⟨h₀,h₁⟩ := leg_bound h.toSample (unit_tip Δ) (show x.1 ≠ 0 from hx)
  rwa [abs_of_nonneg h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
