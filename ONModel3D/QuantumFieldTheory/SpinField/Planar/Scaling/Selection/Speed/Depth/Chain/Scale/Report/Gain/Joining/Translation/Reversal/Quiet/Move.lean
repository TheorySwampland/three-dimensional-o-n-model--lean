module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Paid

/-! On graphs with a valid register the signed test need only agree on the possible updated supports. Passing from the sampled scalar function to its coefficients preserves that restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Filter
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
    (A : Seam.Full e s hK hc v u r M m₁ 0)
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
variable {a : Wide}
open Acceleration.Support (slide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate_price)
open Acceleration
open Precision.Seed.Bare (centered restore back position measurable_position)
open Precision.Count (Connected)
variable {ι₀ : Type*} {l : Filter ι₀} [l.NeBot] {p : ι₀ → ℝ} {H : ℝ}
    (hp : Tendsto p l (𝓝[≠] 0))
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Turn.Seed (Match RowTest Invariant)
open Network.Flow.Mark.Orbit (polarity)

def Turns (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (u r b H : ℝ)
    (l : Filter ι₀) (p : ι₀ → ℝ) {θ : Wide} : Prop :=
  ∀ (σ : Group3) (X Y : Finset Site), X.image (site σ.1) = Y →
    Connected H X → Connected H Y →
    ∀ a : Wide, a₀.val ≤ a.val → a.val ≤ θ.val → ∀ w z, Match (F := G) (u := u)
      (r := r) (X := X) (Y := Y) σ w z → ∀ f f', RowTest a σ w z f f' →
      ∀ᶠ i in l, reported e s v b Set.univ a (chart w) f (p i) =
        polarity σ.2 (chart w).val * reported e s v b Set.univ a (chart z) f' (p i)

include hp in
theorem rooted_invariant
    (ht : Translates (θ := θ) e s v u r b l p)
    (ht' : Turns (θ := θ) e s v u r b H l p) :
    Invariant (rooted A h hs hb hw H) := by
  intro σ X Y eq hx hy a ha hd j w z m f f' hf
  rw [rooted_run A h hs hb hw hp ht hx ha hd,rooted_run A h hs hb hw hp ht hy ha hd]
  exact scalar_sample hp
    (reported_expands A h hs hb hw MeasurableSet.univ ha (chart w) f)
    (reported_expands A h hs hb hw MeasurableSet.univ ha (chart z) f')
    (ht' σ X Y eq hx hy a ha hd w z m f f' hf) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
