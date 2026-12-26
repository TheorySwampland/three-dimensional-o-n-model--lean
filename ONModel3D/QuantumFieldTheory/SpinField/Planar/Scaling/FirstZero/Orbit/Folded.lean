module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Empty
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Collapse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Euler
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Budget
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

theorem Folded.pair (h : Selected ν X z μ Δ q)
    (hs : 0 ≤ s) (hs' : s < 1) (he : q.slope ν z Δ = 2*s^2)
    {A : Evolution.Band} {P N : List (Point 2)} (hf : Degree.Fits A P N)
    (hn : Degree.Separated A P N) :
    |Folded.same q.main ν z P N| ≤ s * Folded.different q.main ν z P N := by
  have hr := Flow.origin_rates h
  rw [he] at hr
  apply Terminal.Matrix.bound_of_euler hs hs'
  intro T
  obtain ⟨Q,hQ⟩ := Evolution.budget_for h.toRegular h.grid T
  obtain ⟨err,herr,ht⟩ := Paired.euler h hr Q A (P.length+N.length) (1,1) T
  refine ⟨err,herr,?_⟩
  filter_upwards [ht] with n hstep
  obtain ⟨D,hD⟩ := hstep Stack.empty (Evolution.Fits.empty Q A)
    (by rw [Stack.empty_total,add_zero];exact hQ)
  obtain ⟨_,hfine⟩ := (hD.bound false).exists
  exact ge_of_tendsto (Folded.empty_limit q.main h.toRegular h.grid hn.disjoint hf.ne_zero _)
    (Folded.estimate q.main h.toRegular hf hn hD.prob hfine)

theorem Folded.comparison (h : Selected ν X z μ Δ q)
    (hs : 0 ≤ s) (hs' : s < 1) (he : q.slope ν z Δ = 2*s^2) :
    Terminal.Comparison (unitReading μ) s := by
  intro k
  have hf := Folded.same_limit h.toSample k
  have hn := (Folded.different_limit h.toSample k).const_mul s
  have ht : Terminal.same (unitReading μ) k / 2^(k+(k+2)) ≤ s * (Terminal.different (unitReading μ) k / 2^(k+(k+2))) := by
    refine le_of_tendsto_of_tendsto hf hn ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
      with u hu₀ hu₁
    obtain ⟨A,hA,hsA⟩ := Degree.band k hu₀ hu₁
    exact (le_abs_self _).trans (Folded.pair h hs hs' he hA hsA)
  rw [← mul_div_assoc] at ht
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(k+(k+2)))).mp ht

theorem Selected.finite_degree (h : Selected ν X z μ Δ q) :
    ∃ d : ℕ, Terminal.Degree (unitReading μ) d := by
  obtain ⟨s,hs,hs',he⟩ := Flow.parameter h
  have hc := Folded.comparison h hs hs' he
  obtain ⟨d,hd,_⟩ := Terminal.degree_of_comparison h.toSample.unit_nonneg h.toSample.unit_zero
    h.toSample.unit_one (fun k => by simpa using h.toSample.unit_step k) hs' hc
  exact ⟨d,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
