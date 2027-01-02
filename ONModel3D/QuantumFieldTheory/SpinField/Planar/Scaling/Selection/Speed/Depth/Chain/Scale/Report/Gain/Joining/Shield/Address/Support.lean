module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Token

/-! Old-site contributions retain the support of the input even when no small ball was hit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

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

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Precision.Seed (valid)
open Transfer.Shell (adjust_le)

def Retained {B : ℝ} (P : Bare F u r X a₀ θ B) :=
  ∀ a j (w : Fiber F u r X) (Y : Finset Site), Y ⊆ X → Carrier F u r Y w.val →
    ∀ f : Table.Map (Site × Fiber F u r X),
      (∀ i (y : Fiber F u r X), Carrier F u r Y y.val → f (i,y) = 0) →
        N.eval _ (P.run a j w) f = 0

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem Retained.located {B : ℝ} {P : Bare F u r X a₀ θ B} (hp : Retained P) :
    P.Located := by
  intro a j w f hf
  refine hp a j (chart w) (tag w) w.property.1 w.property.2 f ?_
  intro i y hy
  apply hf
  rw [Bare.track]
  dsimp only
  split
  · rename_i hi
    exact ⟨insert_subset hi w.property.1,hy.enlarge le_rfl (subset_insert ..)⟩
  exact ⟨w.property.1,hy⟩

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem contact_support {L : Contact.Key F d → ℝ → Table.Map (Contact.Index d)}
    {B : ℝ} (δ : ℝ) (e : Contact.Plan F L B t)
    (hs : Contact.Setup F T u) (hc : 1 ≤ c) (hw : a₀.val < θ.val) (X : Finset Site) :
    Retained (contact δ e hs hc hw r X) := by
  intro a j w Y _ hy f hf
  simp only [contact_run,map_sum,_root_.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  apply mul_left_cancel₀ (Slot.price_pos F a.val w.val).ne'
  rw [mul_zero]
  refine (charge_sum δ hs ((e.series i).bound j) hc a i.1 i.2 w f).unique
    (hasSum_zero.congr_fun fun n => sum_eq_zero fun x hx => ?_)
  rw [charge,Component.paid]
  split
  · rw [hf _ _ (edit_supported hs i.1 n hy hx),mul_zero,mul_zero]
  exact mul_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
