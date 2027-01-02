module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality

/-! The final projection reads exactly the active sites, while retaining the passive graph for the exterior observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u v u X Y V) (D : Bare F u r X η θ B) (E : Bare F u r V η θ C)
local notation "Active" => Mark F u r X
local notation "Fixed" => Fiber F v r Y
local notation "Both" => Mark F u r V
set_option maxHeartbeats 500000

def tag (X : Finset Site) (w : Both) : ℝ := if w.1 = X then 1 else 0

theorem measurable_tag (X : Finset Site) :
    Measurable (tag (F := F) (u := u) (r := r) (V := V) X) :=
  Measurable.ite (measurable_fst (measurableSet_singleton _)) measurable_const measurable_const

theorem tag_bound (X : Finset Site) (w : Both) : |tag X w| ≤ 1 := by
  unfold tag
  split <;> norm_num

def project (X : Finset Site) : N Both →L[ℝ] Space F u r V :=
  N.push Prod.snd (tag X) measurable_snd (measurable_tag X) zero_le_one (tag_bound X)

def finalTest (X : Finset Site) (f : Table.Map (Fiber F u r V)) : Table.Map Both :=
  N.pull Prod.snd (tag X) measurable_snd (measurable_tag X) zero_le_one (tag_bound X) f

theorem legal_final {f : Table.Map (Fiber F u r V)} (hf : Direct.Stack.Symmetric a f) :
    Legal X a (finalTest X f) := by
  constructor
  · intro w hw
    have ht : w.1 ≠ X := fun e => hw e.subset
    rw [finalTest,N.pull_apply,tag,ite_eq_right ht,zero_mul]
  intro w z hw he
  rw [finalTest,N.pull_apply,N.pull_apply,tag,tag,hw]
  split
  · rw [one_mul,one_mul]
    exact hf _ _ he
  simp only [zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
