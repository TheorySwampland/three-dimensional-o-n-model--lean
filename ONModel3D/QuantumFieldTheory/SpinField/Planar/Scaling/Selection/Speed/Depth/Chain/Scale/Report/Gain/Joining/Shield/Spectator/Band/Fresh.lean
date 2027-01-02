module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Core

/-! The actual decision selects the full region of an unseen pin. Separation of the old support supplies the central domain assumption without any new geometric condition. -/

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

variable {V Y : Finset Site} {Z₀ : ∀ i : ↥V, ℝ → Space G v r {i.val}}
    (gU : ∀ i, Motion P Q (Z₀ i))
    (hρ : ∀ i, (stepGerm A h hs hb hw hχ hu hv hg (gU i)).Room ρ)
    (hp : 0 < ρ)
    (hR : 1 ≤ rate G T b r u v d M m θ χ P Q)

def letters (i : ↥V) :=
  input A h hs hb hw hχ hu hv hg (gU i) (hρ i)

set_option maxHeartbeats 1200000 in
theorem fresh_eval (S : Finset ↥V) (i : ↥V) (hi : i ∉ S) (ha : η.val ≤ a.val)
    (j : ℕ) (w : Fiber G u r X) (hx : i.val ∈ X) (hy : i.val ∉ Y)
    (hz : Carrier G u r Y w.val) (f : Table.Map (Site × Fiber G u r X)) :
    N.eval _ ((issue (Cell.choose r V) (letters A h hs hb hw hχ hu hv hg gU hρ)
      hb hp hw hR S i).run a j w) f =
      attach G u r i.val true θ (inner A h hs hb hw hχ hu hg (gU i) j)
        (Shell.test f i.val) (a,w.val) +
      ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j,
        N.eval _ ((outer A h hs hb hw v i.val X).run a p.1 w)
          (focus a χ ((gU i).original.z p.2) f) := by
  exact arrived_eval A h hs hb hw hχ hu hv hg (gU i) (hρ i) hp hR
    ((Cell.choose r V).measurable S (some i)) ha j w hx
    (fun y he => (Cell.choose_iff S w.val y i).mpr ⟨he,hi⟩)
    (fun _ he => (Cell.moat hb.spacing hz hy).domain hs.fit hg he T) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
