module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.ResponseTest

/-! In the vacuum the old graph has empty support. A first hit at a given
site is determined by the terminal values supported on that site alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow MeasureTheory Filter
open Network.Flow.Room (Ample)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Support (Space Fiber Carrier)
open Precision.Seed (Bare)
open scoped Classical Topology NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {Z : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e Z hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (hχ : θ.val < χ.val)
    (hu : r/2 ≤ u) (hv : 0 ≤ v) (hg : u+v < r) {P Q : ℝ}
    {i : Site} {U : ℝ → Space G v r {i}} {ρ : ℝ≥0}

open Acceleration.Start.Local (site region)
variable {X : Finset Site} {a : Wide} {E : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Support (unit)

set_option maxHeartbeats 1200000 in
theorem responseTest_congr (ha : η.val ≤ a.val) (hi : i ∈ X) (k : ℕ)
    {f g' : Table.Map (Site × Fiber G u r X)}
    (he : ∀ t : Fiber G u r X, Carrier G u r {i} t.val → f (i,t) = g' (i,t)) :
    responseTest A h hs hb hw hχ hu hg a i (unit G u r X) f k =
    responseTest A h hs hb hw hχ hu hg a i (unit G u r X) g' k := by
  let w := unit G u r X
  have hlocal : Carrier G u r {i} w.val := (unit G u r {i}).property
  have hf : front a θ w.val i f = front a θ w.val i g' :=
    payment_local hi he le_rfl hlocal true
  have hD := Bulk.law_coeff A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg _).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e Z hc vel h hs hb) k
  refine Table.ext fun z => ?_
  apply mul_left_cancel₀ (Slot.price_pos G χ.val z.val).ne'
  rw [responseTest_at,responseTest_at,hf,
    outer_observed A h hs hb hw v i ha,outer_observed A h hs hb hw v i ha,
    fringe_local hi he hb hD (Cell.measurable_core r u v i) ha (passive_le hu hg) z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
