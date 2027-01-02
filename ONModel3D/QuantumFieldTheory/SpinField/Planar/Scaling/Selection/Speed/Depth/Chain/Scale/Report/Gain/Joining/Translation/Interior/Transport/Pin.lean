module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Deposit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Paid

/-! Extract the full moving coefficient of a marked issue on a physical graph. The derivative term and the response retain precisely the same other letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow MeasureTheory Filter
open Network.Flow.Room (Ample)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Support (Space Fiber Carrier)
open Precision.Seed (Bare)
open scoped Classical Topology NNReal
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Route.Band (Motion rate stepGerm letters cash passive_le responseTest front issue)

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

local notation "Obs" => Table.Map (Fiber G u r X)
local notation "T₀" => Band.letters A h hs hb hw hχ hu hv hg gU hρ
local notation "C₀" => Band.cash hχ (Band.passive_le hu hg)
local notation "P₀" => Band.responseTest A h hs hb hw hχ hu hg a

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

def responseMap (a : Wide) (i : Site) (w : Fiber G u r X) (k : ℕ) :
    Obs →L[ℝ] Table.Map (Fiber G v r {i}) :=
  chargeMap hχ (Band.passive_le hu hg) (Band.single A h hs hb hw v i) a w.val k +
    afterMap v i a χ w.val ((Band.outer A h hs hb hw v i X).run a k w)

theorem responseMap_apply (i : Site) (w : Fiber G u r X) (k : ℕ) (f : Obs) :
    responseMap A h hs hb hw hχ hu hg a i w k f = P₀ i w (fixed f) k :=
  rfl

theorem paid_series (S : Finset ↥V) (i : ↥V) (hi : i ∉ S) (ha : η.val ≤ a.val)
    (w : Fiber G u r X) (hx : i.val ∈ X) (hy : i.val ∉ Y) (hz : Carrier G u r Y w.val)
    {H : ℝ → Obs} (hH : AnalyticAt ℝ H 0) (n : ℕ) :
    Slot.price G a.val w.val * (∑ j ∈ Finset.range (n+1),
      N.eval _ ((Band.issue (Cell.choose r V) T₀ hb hp hw hR S i).run a j w)
        (fixed (Arc.coeff 0 H (n-j)))) =
      Arc.coeff 0 (fun t => N.eval _ (deriv (Z₀ i) t)
        (C₀ (Band.front a θ w.val i.val (fixed (H t))))) n +
      ∑ k ∈ Finset.range (n+1), Arc.coeff 0 (fun t => N.eval _ (Z₀ i t)
        (P₀ i.val w (fixed (H t)) k)) (n-k) := by
  let d₀ := Band.issue (X := X) (Cell.choose r V) T₀ hb hp hw hR S i
  let J := fun j => N.reindex Prod.snd measurable_snd (d₀.run a j w)
  refine issued_series (gU i) J (Slot.price G a.val w.val)
    (cashMap hχ (Band.passive_le hu hg) a w.val i.val)
    (responseMap A h hs hb hw hχ hu hg a i.val w) ?_ hH n
  intro j f
  exact Band.paid A h hs hb hw hχ hu hv hg gU hρ hp hR S i hi ha j w hx hy hz (fixed f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
