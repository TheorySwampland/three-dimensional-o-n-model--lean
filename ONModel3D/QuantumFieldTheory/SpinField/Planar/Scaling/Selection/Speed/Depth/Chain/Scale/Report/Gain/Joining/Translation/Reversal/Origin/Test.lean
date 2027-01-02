module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Equate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Neutral

/-! Compare two measurements after attaching an arbitrary adjacent input. Permuting graphs leaves the unpriced reading unchanged on point masses, and testedness extends the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

theorem points {x y : Fiber F u r X} (η : Wide) (h : nodes x.val = nodes y.val) :
    Same η (Support.point η x) (Support.point η y) := by
  intro R hR
  simp only [Support.point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  exact hR _ _ h

theorem test {x y : Space F u r X} {T : Space F u r X →L[ℝ] ℝ}
    (h : Same η x y) (hT : Tested T)
    (hp : ∀ a b : Fiber F u r X, nodes a.val = nodes b.val → T (Support.point η a) = T (Support.point η b)) :
    T x = T y := by
  obtain ⟨R,hR⟩ := hT
  rw [hR,hR]
  refine h R fun a b he => ?_
  have he' := hp a b he
  simp only [hR,Support.point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul] at he'
  exact he'

variable (h : RoomFor r u v w X Y Z) (η : Wide) (T : Space F w r Z →L[ℝ] ℝ)

def left (y : Space F v r Y) : Space F u r X →L[ℝ] ℝ :=
  (T.comp (h.fuse η)).comp (N.right y)

def right (x : Space F u r X) : Space F v r Y →L[ℝ] ℝ :=
  (T.comp (h.fuse η)).comp (N.product x)

variable {T}

theorem tested_left (ht : Tested T) (y : Space F v r Y) : Tested (left h η T y) :=
  Parent.tested_left (h.tested η ht) y

theorem tested_right (ht : Tested T) (x : Space F u r X) : Tested (right h η T x) :=
  Parent.tested_right (h.tested η ht) x

theorem left_apply (x : Space F u r X) (y : Space F v r Y) :
    left h η T y x = T (h.glue η x y) := rfl

theorem right_apply (x : Space F u r X) (y : Space F v r Y) :
    right h η T x y = T (h.glue η x y) := rfl

theorem same {a b : Space F u r X}
    (e : ∀ T : Space F u r X →L[ℝ] ℝ, Tested T →
      (∀ x y : Fiber F u r X, nodes x.val = nodes y.val →
        T (Support.point η x) = T (Support.point η y)) → T a = T b) :
    Same η a b := by
  intro R hR
  refine e ((N.eval _).flip R) ⟨R,fun _ => rfl⟩ ?_
  intro x y he
  exact points (x := x) (y := y) η he R hR

set_option maxHeartbeats 900000 in
theorem glue_right (x : Space F u r X) {y z : Space F v r Y} (he : Same η y z) :
    Same η (h.glue η x y) (h.glue η x z) := by
  refine same η fun T ht hp => ?_
  rw [← left_apply,← left_apply h η x z]
  refine congrFun (Parent.on_points η (tested_left h η ht y) (tested_left h η ht z) ?_) x
  intro a
  rw [left_apply,left_apply,← right_apply,← right_apply h η _ z]
  refine test he (tested_right h η ht (Support.point η a)) ?_
  intro b c hb
  rw [right_apply,right_apply,h.point,h.point]
  refine hp _ _ ?_
  change nodes (Flow.join a.val b.val) = nodes (Flow.join a.val c.val)
  rw [nodes_join,nodes_join,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
