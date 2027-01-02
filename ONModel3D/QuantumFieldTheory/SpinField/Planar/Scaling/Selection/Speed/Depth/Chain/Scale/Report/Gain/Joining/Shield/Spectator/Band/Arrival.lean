module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Outer

/-! At each first visit, recover the actual derivative and inner insertion plus the full convolution of the old bulk response with the passive letter. -/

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

variable (gU : Motion P Q U) (hρ : (stepGerm A h hs hb hw hχ hu hv hg gU).Room ρ)
    (hp : 0 < ρ)
    (hR : 1 ≤ rate G T b r u v d M m θ χ P Q)

def arrived (hE : MeasurableSet E) (X : Finset Site) :
    Bare G u r X η θ (Bulk.rate G T b r (rate G T b r u v d M m θ χ P Q)) :=
  let z := input A h hs hb hw hχ hu hv hg gU hρ
  bare hb hE z.expansion hp z.law hw hR X

set_option maxHeartbeats 1350000 in
theorem arrived_eval (hE : MeasurableSet E) (ha : η.val ≤ a.val)
    (j : ℕ) (w : Fiber G u r X) (hi : i ∈ X)
    (he : ∀ y, site r y = i → (w.val,y) ∈ E)
    (hd : ∀ y ∈ Cell.core r u v i, (w.val,y) ∈ Bulk.domain G T)
    (f : Table.Map (Site × Fiber G u r X)) :
    N.eval _ ((arrived A h hs hb hw hχ hu hv hg gU hρ hp hR hE X).run a j w) f =
      attach G u r i true θ (inner A h hs hb hw hχ hu hg gU j)
        (Shell.test f i) (a,w.val) +
      ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j,
        N.eval _ ((outer A h hs hb hw v i X).run a p.1 w)
          (focus a χ (gU.original.z p.2) f) := by
  simp_rw [outer_observed A h hs hb hw v i ha]
  refine Band.split hb hE ha (Cell.measurable_core r u v i)
    (input A h hs hb hw hχ hu hv hg gU hρ) hp hw hR j
    (inner A h hs hb hw hχ hu hg gU j) (_root_.Finset.HasAntidiagonal.antidiagonal j)
    (fun p => bundle (A.stage.bulk.normal p.1)) (fun p => gU.original.z p.2)
    (input_coeff A h hs hb hw hχ hu hv hg gU hρ j) (fun p => ?_) w hi
    (Cell.volume_pos hb.spacing hu hv hg i) he
    (fun y hy => ⟨hd y hy,Cell.site_eq hb.spacing hu hg hy⟩) f
  exact Bulk.law_coeff A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg _).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e Z hc vel h hs hb) p.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
