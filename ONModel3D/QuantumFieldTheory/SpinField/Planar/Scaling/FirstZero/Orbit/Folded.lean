module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Empty
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Collapse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Euler
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Bound

/-! The signed component of the coupled Euler transfer bounds the
two allocations of the positive pair. Passing to unit separation gives
the finite-degree comparison on the returning sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Collision.Ring (Stack)
open scoped Topology

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2}
    {Δ s : ℝ} {q : Cycle}

variable {Γ : Ring.Gauge}

theorem Folded.pair_at (h : SelectedAt ν X z μ Γ q)
    (hs : 0 ≤ s) (hs' : s < 1) (he : q.slopeAt ν z Γ = 2*s^2)
    {A : Evolution.Band} {P N : List (Point 2)} (hf : Degree.Fits A P N)
    (hn : Degree.Separated A P N) :
    |Folded.same q.main ν z P N| ≤ s * Folded.different q.main ν z P N := by
  have hr := Flow.origin_rates_at h
  rw [he] at hr
  apply Terminal.Matrix.bound_of_euler hs hs'
  intro T
  obtain ⟨Q,hc,hQ⟩ := Flow.budget_for_at h T
  obtain ⟨err,herr,ht⟩ := Paired.euler_at h hr Q hc A (P.length+N.length) (1,1) T
  refine ⟨err,herr,?_⟩
  filter_upwards [ht] with n hstep
  obtain ⟨D,hD⟩ := hstep Stack.empty (Evolution.FitsAt.empty Q A)
    (by rw [Stack.empty_total,add_zero];exact hQ)
  obtain ⟨_,hfine⟩ := (hD.bound false).exists
  exact ge_of_tendsto (Folded.empty_limit_on q.main h.toSeparatedBound hn.disjoint hf.ne_zero _)
    (Folded.estimate_at q.main h.free z hf hn hD.prob hfine)

theorem Folded.comparison_at (h : SelectedAt ν X z μ Γ q)
    (hs : 0 ≤ s) (hs' : s < 1) (he : q.slopeAt ν z Γ = 2*s^2) :
    Terminal.Comparison (unitReading μ) s := by
  intro k
  have hf := Folded.same_limit_at h.toSampleAt k
  have hn := (Folded.different_limit_at h.toSampleAt k).const_mul s
  have ht : Terminal.same (unitReading μ) k / 2^(k+(k+2)) ≤ s * (Terminal.different (unitReading μ) k / 2^(k+(k+2))) := by
    refine le_of_tendsto_of_tendsto hf hn ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
      with u hu₀ hu₁
    obtain ⟨A,hA,hsA⟩ := Degree.band k hu₀ hu₁
    exact (le_abs_self _).trans (Folded.pair_at h hs hs' he hA hsA)
  rw [← mul_div_assoc] at ht
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(k+(k+2)))).mp ht

theorem SelectedAt.finite_degree (h : SelectedAt ν X z μ Γ q) :
    ∃ d : ℕ, Terminal.Degree (unitReading μ) d := by
  obtain ⟨s,hs,hs',he⟩ := Flow.parameter_at h
  have hc := Folded.comparison_at h hs hs' he
  obtain ⟨d,hd,_⟩ := Terminal.degree_of_comparison h.toSnapshot.unit_nonneg h.toSnapshot.unit_zero
    h.first (fun k => by simpa using h.toSnapshot.unit_step h.first k) hs' hc
  exact ⟨d,hd⟩

theorem Folded.pair (h : Selected ν X z μ Δ q)
    (hs : 0 ≤ s) (hs' : s < 1) (he : q.slope ν z Δ = 2*s^2)
    {A : Evolution.Band} {P N : List (Point 2)} (hf : Degree.Fits A P N)
    (hn : Degree.Separated A P N) :
    |Folded.same q.main ν z P N| ≤ s * Folded.different q.main ν z P N := by
  rw [← Layers.slope_power q ν z Δ] at he
  exact Folded.pair_at h.general hs hs' he hf hn

theorem Folded.comparison (h : Selected ν X z μ Δ q)
    (hs : 0 ≤ s) (hs' : s < 1) (he : q.slope ν z Δ = 2*s^2) :
    Terminal.Comparison (unitReading μ) s := by
  rw [← Layers.slope_power q ν z Δ] at he
  exact Folded.comparison_at h.general hs hs' he

theorem Selected.finite_degree (h : Selected ν X z μ Δ q) :
    ∃ d : ℕ, Terminal.Degree (unitReading μ) d :=
  h.general.finite_degree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
