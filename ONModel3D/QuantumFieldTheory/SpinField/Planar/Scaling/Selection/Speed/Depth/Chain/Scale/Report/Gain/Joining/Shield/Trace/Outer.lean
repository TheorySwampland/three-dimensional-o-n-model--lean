module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Surplus

/-! Exiting a retained region uses precisely the ordinary and marked volume kernels on the complement. The price counts just that complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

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
    (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)


open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
variable {a : Wide}

def outerBare (V X : Finset Site) (hD : MeasurableSet D) :
    Bare G u r V a₀ θ (Bulk.rate G T b r M.bulk) :=
  Bulk.bare hb (measured r (V \ X) hD) A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one V

def outer (V X : Finset Site) :
    Kernels I Z G u r V a₀ θ (Bulk.rate G T b r M.bulk) (Bulk.rate G T b r C)
      (fee G T b r C Z) where
  ordinary S := outerBare A h hs hb hw V X (R.measurable S none)
  localPart := (reduced A h hs hb hw R E hC hτ (sdiff_subset : V \ X ⊆ V)).localPart
  ordinary_priced S := Bulk.natural hb (measured r (V \ X) (R.measurable S none)) A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one V
  local_priced := (reduced A h hs hb hw R E hC hτ (sdiff_subset : V \ X ⊆ V)).local_priced
  positive := (reduced A h hs hb hw R E hC hτ (sdiff_subset : V \ X ⊆ V)).positive
  total := (reduced A h hs hb hw R E hC hτ (sdiff_subset : V \ X ⊆ V)).total

theorem outer_cheap (V X : Finset Site) :
    Cheap (outer A h hs hb hw R E hC hτ V X) (V \ X) where
  direct S := cost_bulk hb (R.measurable S none) A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one sdiff_subset
  marked := (cheap A h hs hb hw R E hC hτ (sdiff_subset : V \ X ⊆ V)).marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
