module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Settled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Pairing

/-! Represent the reported row by the original whole physical operator and its empty-bulk restriction, using the same coefficient at every occurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Calibration.Parent.Seed.Shell (shell atSite)
open Slot (price price_pos)
open Residue (Expands)

theorem volume_zero {a : Wide} (ha : a₀.val ≤ a.val)
    (i : ℕ) (w : Fiber G u r X) (f : Table.Map (Site × Fiber G u r X)) :
    N.eval _ ((volumeRow A h hs hb hw MeasurableSet.empty X).run a i w) f = 0 := by
  rw [volumeRow,Bulk.kernel_eval _ _ _ _ _ _ _ ha]
  simp [Bulk.weight]

theorem settled_formula (hD : MeasurableSet D) {a : Wide} (ha : a₀.val ≤ a.val)
    (i : ℕ) (w : Fiber G u r X) (f : Table.Map (Site × Fiber G u r X)) :
    N.eval _ ((settled A h hs hb hw hD X).run a i w) f =
      N.eval _ ((A.bare h hs hb hw hD X).run a i w) f -
      N.eval _ ((A.bare h hs hb hw MeasurableSet.empty X).run a i w) f +
      ((shell X).card : ℝ)⁻¹ * ∑ z ∈ shell X,
        N.eval _ ((A.bare h hs hb hw MeasurableSet.empty X).run a i w) (atSite z f) := by
  simp only [decomposed A h hs hb hw _ X,settled,Bare.add,map_add,_root_.add_apply,
    volume_zero A h hs hb hw ha,add_zero,Bare.quiet,
    Calibration.Parent.Seed.Shell.evaluate,sum_add_distrib,mul_add]
  abel

def values (F : Frame κ) (a : Wide) (c : ℝ) {r u : ℝ} {X : Finset Site}
    (f : Table.Map (Site × Fiber F u r X)) (i : Site) (w : Flow.Family) :=
  if hw : Acceleration.Support.Carrier F u r X w then
    (Slot.price F a.val w * f (i,⟨w,hw⟩)) / Transfer.amount c w else 0

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem values_read {a : Wide} (f : Table.Map (Site × Fiber G u r X))
    (hc : 1 ≤ c) (p : Site × Fiber G u r X) :
    Slot.price G a.val p.2.val * f p = Transfer.amount c p.2.val * values G a c f p.1 p.2.val := by
  have hc' := zero_lt_one.trans_le hc
  rw [values,dite_eq_left p.2.property,Transfer.amount,mul_div_cancel₀ _ (pow_ne_zero _ hc'.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
