module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Vanishing
import Mathlib.Tactic.Linarith

/-! # Trace decay after local refinements with a summable error -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable {T : ℕ → Stencil} {R u : ℕ → ℕ} {V : ℕ → Column}
    {F : ℕ → Observable}

theorem expense_zero (hν : IsFreeBoundaryState betaChi ν)
    {U : Column} (h : Ready U) :
    Tendsto (fun d => expense ν d U) atTop (𝓝 0) := by
  simpa only [expense,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ => (slope_zero hν (h i) i).pow 2))

theorem Refinement.small (h : Refinement ν u F)
    (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u atTop atTop)
    (hv : ∀ n, Ready (V n)) (he : ∀ n, divergence (V n) = F n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ U : Column, Ready U ∧ divergence U = F n ∧
      108 * expense ν (u n) U < ε := by
  let η := Real.sqrt (ε/1296)
  have hs : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := h.finite hν hs
  have ht : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N,
      expense ν (u n) (V i) < ε/432 :=
    (eventually_all_finset _).mpr fun i _ =>
      ((expense_zero hν (hv i)).comp hu).eventually_lt_const (by positivity)
  filter_upwards [hN,ht,hu.eventually (eventually_gt_atTop 0)] with n hn hT hd
  obtain ⟨i,hi,hi'⟩ := hn
  obtain ⟨W,hw,hW,hg⟩ := hi'.lift
  refine ⟨V i + W,(hv i).add hw,?_,?_⟩
  · rw [divergence_add,he,hW,add_comm,sub_add_cancel]
  have he' : η^2 = ε/1296 := Real.sq_sqrt (by positivity)
  linarith only [expense_add hν (hv i) hw hd,hT i (Finset.mem_range.mpr hi),he',hg]

theorem Refinement.vanishes
    (h : Refinement ν stride (fun n => divergence (weighted (T n) (R n) (stride n))))
    (hν : IsFreeBoundaryState betaChi ν) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs := h.small hν stride_tendsto (fun n => weighted_ready (T n) (R n) (stride n))
    (fun _ => rfl) hε
  filter_upwards [hs,stride_tendsto.eventually (eventually_gt_atTop 0)] with n hn hd
  obtain ⟨U,hu,he,hl⟩ := hn
  let X := ((T n).mirror ν (R n)).trace
  have hp : index (stride n) + 1 ≤ n+1 := (index_succ hd).trans_le (stride_lower n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ Mirror.reading (mirrors T R ν) n from
    X.nonneg hν _)]
  exact (axis.pair_antitone (Threshold.reflected hν).1 X.finite X.above X.regular hp).trans_lt
    ((weighted_bound hν _ _ hd hu he.symm).trans_lt hl)

theorem Refinement.sparse (h : Refinement ν id (fun d => divergence (V d)))
    (hν : IsFreeBoundaryState betaChi ν) {e : Experiment ν}
    (he : e.mirror = mirrors T R ν) (hs : Source T R (fun d => divergence (V d)))
    (hv : ∀ d, Ready (V d)) : (e.trial hν).Sparse := by
  apply sparse_of_heat hν
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.small hν tendsto_id hv (fun _ => rfl) hε,eventually_gt_atTop 0]
    with d hd hd'
  obtain ⟨U,hu,he',hl⟩ := hd
  rw [Real.dist_eq,sub_zero,Experiment.heat,he,
    abs_of_nonneg (show 0 ≤ Mirror.reading (mirrors T R ν) (index d) from
      ((mirrors T R ν) _).trace.nonneg hν _)]
  rcases hs d hd' with hw | hw
  · exact (column_le hν _ _ hd' hu (he'.trans hw).symm).trans_lt hl
  exact (weighted_bound hν _ _ hd' hu (he'.trans hw).symm).trans_lt hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
