module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reprice

/-! Moving the fee between a passive slot and a measured incoming operation preserves the price-restored response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}
open Transfer (amount)
open Diamond (Natural Linked)
open Scaling.Selection.Letter.Period.Magnetic (N)
variable {a : Wide} {c : ℝ}
    {P : Table.Map (Site × Fiber F u r X)} {Q : Table.Map (Site × Fiber F u r U)}

open Precision.Seed (Bare)
open Acceleration.Start (damp damp_bound measurable_damp price_damp)
variable {η θ : Wide} {L : ℝ}

def single (i : Site) (Q : Table.Map (Site × Fiber F u r U)) :=
  N.pre (Prod.mk i) measurable_prodMk_left Q

theorem single_apply (i : Site) (Q : Table.Map (Site × Fiber F u r U)) (w : Fiber F u r U) :
    single i Q w = Q (i,w) := N.pre_apply ..

theorem single_held (i : Site) (Q : Table.Map (Site × Fiber F u r U)) :
    fixed (single i Q) = held i Q := by
  refine Table.ext fun ⟨x,y⟩ => ?_
  rw [fixed_apply,single_apply,held_apply]

theorem reprice (D : Bare F u r X η θ L) (hD : D.Natural)
    (ha : η.val ≤ a.val) (hθ : a.val ≤ θ.val)
    (P Q : Table.Map (Site × Fiber F u r X))
    (he : ∀ y, Slot.price F θ.val y.2.val * P y = Slot.price F a.val y.2.val * Q y)
    (w : Fiber F u r X) (j : ℕ) :
    Component.value D θ j P w = Component.value D a j Q w := by
  let m := fun w : Site × Fiber F u r X => damp F (θ.val-a.val) w.2.val
  have hm : Measurable m := (measurable_damp ..).comp (measurable_subtypeVal.comp measurable_snd)
  have hm' : ∀ w, |m w| ≤ 1 := fun _ => damp_bound _ (sub_nonneg.mpr hθ) _
  have hx : P = N.pull id m measurable_id hm zero_le_one hm' Q := by
    refine Table.ext fun y => mul_left_cancel₀ (Slot.price_pos F θ.val y.2.val).ne' ?_
    rw [he,N.pull_apply,id_eq,← mul_assoc]
    dsimp only [m]
    rw [price_damp,sub_sub_cancel]
  have hh := congrArg (fun n => N.eval _ n Q) (hD a θ ha hθ le_rfl j w)
  dsimp only [Bare.reprice] at hh
  rw [N.eval_push,map_smul,_root_.smul_apply,smul_eq_mul] at hh
  rw [Component.value,Component.value,hx,hh,← mul_assoc,price_damp,sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
