module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Split

/-! Use exactly the old bulk row on the outer portion of a fresh cell. Its coefficient is the same observed kernel as in the unmarked program. -/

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

def outer (v : ℝ) (i : Site) (X : Finset Site) :
    Bare G u r X η θ (Bulk.rate G T b r M.bulk) :=
  Bulk.bare hb (measurable_fringe r i (Cell.measurable_core r u v i)) A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg _).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e Z hc vel h hs hb) hw A.stage.bulk_one X

theorem outer_observed (v : ℝ) (i : Site) (ha : η.val ≤ a.val) (j : ℕ)
    (w : Fiber G u r X) (f : Table.Map (Site × Fiber G u r X)) :
    N.eval _ ((outer A h hs hb hw v i X).run a j w) f =
      Bulk.observed hb T a (measurable_fringe r i (Cell.measurable_core r u v i))
        w f (A.stage.bulk.z j) :=
  Bulk.kernel_eval hb (measurable_fringe r i (Cell.measurable_core r u v i)) A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg _).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e Z hc vel h hs hb) hw A.stage.bulk_one ha j w f

def inner (gU : Motion P Q U) (j : ℕ) :=
  (responseGerm (single A h hs hb hw v i) hχ (passive_le hu hg)
    gU.original gU.slope).z j

theorem inner_exact (gU : Motion P Q U) (j : ℕ) :
    inner A h hs hb hw hχ hu hg gU j =
      direct G r i hχ (passive_le hu hg) (gU.slope.z j) +
      ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j,
        localStep (single A h hs hb hw v i) hχ (passive_le hu hg) p.1
          (gU.original.z p.2) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
