module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded.Empty
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded.Collapse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Euler
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Bound

/-! The signed component of the coupled Euler transfer bounds the
two allocations of the positive pair. Passing to unit separation gives
the finite-degree comparison on the returning sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle unitReading)
open Collision.Ring (Stack)
open scoped Topology

variable {ν : Path} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2}
    {s : ℝ} {q : Cycle}

variable {Γ : Ring.Gauge}

theorem Folded.pair_of_rates (h : SelectedAt ν X z μ Γ q)
    (hs : 0 ≤ s) (hs' : s < 1)
    (hr : Flow.RatesAt q ν z Γ (unitReading μ) false 0 (2*s^2) 0)
    {A : Evolution.Band} {P N : List (Point 2)} (hf : Degree.Fits A P N)
    (hn : Degree.Separated A P N) :
    |Folded.same q.main ν z P N| ≤ s * Folded.different q.main ν z P N := by
  apply Terminal.Matrix.bound_of_euler hs hs'
  intro T
  obtain ⟨Q,hc,hQ⟩ := Flow.budget_for_at h T
  obtain ⟨err,herr,ht⟩ := Paired.euler_at h hr Q hc A (P.length+N.length) (1,1) T
  refine ⟨err,herr,?_⟩
  filter_upwards [ht] with n hstep
  obtain ⟨D,hD⟩ := hstep Stack.empty (FitsAt.empty Q A)
    (by rw [Stack.empty_total,add_zero];exact hQ)
  obtain ⟨_,hfine⟩ := (hD.bound false).exists
  exact ge_of_tendsto (Folded.empty_limit_on q.main h.toSeparatedBound hn.disjoint hf.ne_zero _)
    (Folded.estimate_at q.main h.free z hf hn hD.prob hfine)

theorem Folded.comparison_of_rates (h : SelectedAt ν X z μ Γ q)
    (hs : 0 ≤ s) (hs' : s < 1)
    (hr : Flow.RatesAt q ν z Γ (unitReading μ) false 0 (2*s^2) 0) :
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
    exact (le_abs_self _).trans (Folded.pair_of_rates h hs hs' hr hA hsA)
  rw [← mul_div_assoc] at ht
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^(k+(k+2)))).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
