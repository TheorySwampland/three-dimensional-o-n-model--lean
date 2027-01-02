module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gap

/-! A first activation appends a fresh graph in one of two orders. The join is masked on incompatible pairs before it is extended to all input tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}

def blend (first : Bool) (w z : Flow.Family) :=
  if first then Flow.join z w else Flow.join w z

theorem measurable_blend (first : Bool) :
    Measurable fun p : Flow.Family × Flow.Family => blend first p.1 p.2 := by
  cases first
  · exact measurable_join
  exact measurable_join.comp (measurable_snd.prodMk measurable_fst)

theorem carrier_blend (hw : Carrier F u r X w) (hz : Carrier F u r X z)
    (hf : FreePair F.protect F.ratio.val w z) :
    Carrier F u r X (blend first w z) := by
  cases first
  · exact joined hw hz hf
  exact joined hz hw hf.swap

theorem price_blend (h : a.val ≤ χ.val) :
    Slot.price F a.val (blend first w z) ≤ Slot.price F a.val w * Slot.price F χ.val z := by
  have hz : Slot.price F a.val z ≤ Slot.price F χ.val z := by
    have hp := mul_le_of_le_one_right (Slot.price_pos F χ.val z).le
      ((le_abs_self _).trans (damp_bound F (sub_nonneg.mpr h) z))
    rwa [price_damp,sub_sub_cancel] at hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (Slot.price_pos ..).le)
  cases first
  · exact Slot.price_join _ a.nonneg _ _
  rw [mul_comm]
  exact Slot.price_join _ a.nonneg _ _

def permit (F : Frame κ) (w z : Flow.Family) : ℝ :=
  if FreePair F.protect F.ratio.val w z then 1 else 0

theorem measurable_permit (F : Frame κ) :
    Measurable fun p : Flow.Family × Flow.Family => permit F p.1 p.2 := by
  refine measurable_family_prod fun n => ?_
  have h : Measurable fun p : Flow.Family × (Fin n → Item) => permit F ⟨n,p.2⟩ p.1 := by
    refine measurable_family_prod fun m => ?_
    let D := {p : (Fin m → Item) × (Fin n → Item) |
      ∀ i j, Free F.protect F.ratio.val (p.2 i) (p.1 j)}
    have hd : MeasurableSet D := by
      simp only [D,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        (measurableSet_free F.protect F.ratio.val).preimage
          (f := fun p : (Fin m → Item) × (Fin n → Item) => (p.2 i,p.1 j))
          (((measurable_pi_apply i).comp measurable_snd).prodMk
            ((measurable_pi_apply j).comp measurable_fst))
    exact Measurable.ite hd measurable_const measurable_const
  exact h.comp (measurable_snd.prodMk measurable_fst)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
