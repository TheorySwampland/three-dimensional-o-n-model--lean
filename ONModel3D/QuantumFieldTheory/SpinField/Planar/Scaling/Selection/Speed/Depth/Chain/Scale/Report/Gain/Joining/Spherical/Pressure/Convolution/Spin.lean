module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Joint

/-! The sign on a pooled family is the product of its signs. This gives an
identity of normal graph measures before passing to the commutative quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Spherical.Projection

set_option maxHeartbeats 440000
open Function
open Mark (negative)
open Mark.Orbit (polarity)
open Spherical.Projection.Polarity (neg)

theorem pull_neg : Pulls neg := by
  unfold neg
  apply pull_push

theorem neg_reprice (M : Model F) (hs : 0 < s) (r : ℝ) (x : N Graph) :
    neg (reprice M hs r x) = reprice M hs r (neg x) := by
  apply N.ext
  intro T
  exact congrFun (test_raw M s ((pull_neg.comp (reprice_pull M hs r)) T)
    (((reprice_pull M hs r).comp pull_neg) T) fun g => by
      simp only [reprice_raw,Polarity.neg_raw,map_smul]) x

variable {J : Type} [Fintype J] [Nonempty J] (M : Model F) (s : ℝ)

private theorem neg_slot [DecidableEq J] (x : J → N Graph) (i : J) :
    Pulls (fun z => M.collect s J (fun j => neg (update x i z j))) := by
  have he (z : N Graph) : (fun j => neg (update x i z j)) =
      update (fun j => neg (x j)) i (neg z) := by
    funext j
    by_cases h : j = i
    · subst j
      rw [update_self,update_self]
    rw [update_of_ne h,update_of_ne h]
  simp_rw [he]
  exact (collect_pull M s _ i).comp pull_neg

theorem neg_collect (x : J → N Graph) :
    neg (M.collect s J x) = M.collect s J (fun j => neg (x j)) := by
  refine by_slots M s (fun _ _ => True)
    (fun y => neg (M.collect s J y) = M.collect s J (fun j => neg (y j))) x ?_ ?_
  · intro y i h
    apply N.ext
    intro T
    exact congrFun (test_raw M s ((pull_neg.comp (collect_pull M s y i)) T)
      (neg_slot M s y i T) fun g => congrArg (fun z => N.eval _ z T) (h g trivial)) (x i)
  intro g _
  rw [M.collect_raw,Polarity.neg_raw,Polarity.pool_sign]
  simp only [Polarity.neg_raw]
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun j => polarity negative (g j).word)
    (fun j => M.raw s (g j)),M.collect_raw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
