module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Schedule

/-! A bounded terminal mask for all histories whose recorded sites lie in one fixed set. Its value is tested only after the full insertion sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (drop drop_point)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a : Wide} {n i j k l : ℕ} {h : RoomFor r u v u X Y V}
    {D : Bare F u r X η θ B} {E : Bare F u r V η θ C}
    {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (ha : η.val < a.val) (hb : a.val < θ.val)

set_option maxHeartbeats 1000000

def stamp (X : Finset Site) (w : Mark F u r V) : ℝ := if w.1 ⊆ X then 1 else 0

theorem stamp_measurable (X : Finset Site) :
    Measurable (stamp (F := F) (u := u) (r := r) (V := V) X) := by
  have hs : MeasurableSet {z : Finset Site | z ⊆ X} := Set.to_countable _ |>.measurableSet
  exact Measurable.ite (measurable_fst hs) measurable_const measurable_const

theorem stamp_bound (X : Finset Site) (w : Mark F u r V) : |stamp X w| ≤ 1 := by
  unfold stamp
  split <;> norm_num

def mask (X : Finset Site) (f : Table.Map (Fiber F u r V)) : Table.Map (Mark F u r V) :=
  N.pull Prod.snd (stamp X) measurable_snd (stamp_measurable X) zero_le_one (stamp_bound X) f

theorem mask_apply (X : Finset Site) (f : Table.Map (Fiber F u r V)) (w : Mark F u r V) :
    mask X f w = stamp X w * f w.2 := N.pull_apply ..

theorem legal {f : Table.Map (Fiber F u r V)} (hf : Symmetric a f) :
    Passive.Legal X a (mask X f) := by
  constructor
  · intro w hw
    rw [mask_apply,stamp,ite_eq_right hw,zero_mul]
  intro w z hw he
  rw [mask_apply,mask_apply,stamp,stamp,hw]
  split
  · rw [one_mul,one_mul]
    exact hf _ _ he
  simp only [zero_mul,mul_zero]

theorem mask_bound {f : Table.Map (Fiber F u r V)} (X : Finset Site) :
    ‖mask X f‖ ≤ ‖f‖ := by
  refine (Table.norm_le (norm_nonneg _)).mpr fun w => ?_
  rw [mask_apply,norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (stamp_bound ..)).trans (Table.norm_eval_le ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
