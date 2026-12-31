module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Limit
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strong density at a fixed annulus does not require a
particular preparation of the test vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

open Radial (Strong moved smooth near)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (conjugate mem_conjugate)
open Real (log exp)

variable [CompleteSpace H] {G : Ground H} {r R : ℝ} {A B : H →L[ℂ] H}

open MeasureTheory

namespace Region

theorem dense_annular (h : Region G U V l) (hr : 0 < r) :
    Dense {x | ∃ A, Annular G U V l r (16/r) A ∧ A G.vacuum = x} := by
  let M := h.toRelations.motion
  have he (x : H) : M.value 0 x = x := DFunLike.congr_fun h.toRelations.identity x
  let Z := {y | ∃ A, Annular G U V l r (16/r) A ∧ A G.vacuum = y}
  have hsmooth : {y | ContDiffAt ℝ 1 (path U V l y) 0} ⊆ closure Z := by
    intro y hy
    obtain ⟨A,hA,ht⟩ := Annular.approx h hr hy
    exact mem_closure_of_tendsto ht.fst_nhds (.of_forall fun n => ⟨A n,hA n,rfl⟩)
  intro x
  rw [← closure_closure]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨K,b,hb⟩ := patch
  obtain ⟨a,ha,hu⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((M.continuous x).continuousAt.eventually (Metric.ball_mem_nhds (M.value 0 x) (half_pos hε)))
  let R := min b a
  have hR : 0 < R := lt_min hb.radius ha
  let ψ : ContDiffBump (0 : Parameter) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let f := ψ.normed volume
  have hf : ContDiff ℝ ∞ f := ψ.contDiff_normed
  have hc : HasCompactSupport f := ψ.hasCompactSupport_normed
  have hs (z : Parameter) (hz : f z ≠ 0) : z ∈ Metric.ball 0 R := by
    change z ∈ Function.support f at hz
    rw [ψ.support_normed_eq] at hz
    exact hz
  let B := M.average hf.continuous hc
  have hm : ContDiffAt ℝ ∞ (fun g => (M.value g).comp B) 0 :=
    h.toRelations.smooth_motion hb hf hc fun z hz => Metric.ball_subset_ball (min_le_left ..) (hs z hz)
  have hy : ContDiffAt ℝ ∞ (path U V l (B x)) 0 :=
    ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).contDiff.contDiffAt.comp 0 hm
  refine ⟨B x,hsmooth (hy.of_le (m := 1) (by simp)),?_⟩
  let D := Metric.closedBall (0:Parameter) R
  have hd : IsCompact D := isCompact_closedBall _ _
  have hz {z : Parameter} (h : z ∉ D) : f z = 0 := by
    by_contra hn
    exact h (Metric.ball_subset_closedBall (hs _ hn))
  have hmass : ∫ z in D, f z = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => hz h)).trans ψ.integral_normed
  have hnear (z) (h : z ∈ D) : dist (M.value z x) (M.value 0 x) < ε/2 :=
    hu (Metric.closedBall_subset_closedBall (show R ≤ a from min_le_right ..) h)
  have hv := Limit.close hd hf.continuous ψ.nonneg_normed hmass
    (M.continuous x).continuousOn hnear
  rw [he,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z h => by rw [hz h,zero_smul])] at hv
  rw [dist_comm,show B x = ∫ z, f z • M.value z x from M.average_apply hf.continuous hc x]
  exact hv.trans_lt (half_lt_self hε)

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
