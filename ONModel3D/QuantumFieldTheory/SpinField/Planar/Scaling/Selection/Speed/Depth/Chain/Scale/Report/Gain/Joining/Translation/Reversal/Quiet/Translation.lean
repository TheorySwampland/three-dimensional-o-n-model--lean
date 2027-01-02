module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! Use equality on the physical samples to move the actual bare row back from the anchored chart. The same law applies at every legal width. -/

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

def Translates (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (u r b : ℝ)
    (l : Filter ι₀) (p : ι₀ → ℝ) {θ : Wide} : Prop :=
  ∀ {X Y : Finset Site} {z : Site} (hz : Register.shift z X = Y)
    (a : Wide), a₀.val ≤ a.val → a.val ≤ θ.val → ∀ w : Fiber G u r X,
    ∀ f : Table.Map (Site × Fiber G u r Y), ∀ᶠ i in l,
      reported e s v b Set.univ a w (N.pre (position hz) (measurable_position hz) f) (p i) =
      reported e s v b Set.univ a (slide hz w) f (p i)

variable (ht : Translates (θ := θ) e s v u r b l p)
include hp ht in
theorem spatial_run {z : Site} (hz : Register.shift z X = Y)
    (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val) (j : ℕ) (w : Fiber G u r X) :
    (settled A h hs hb hw MeasurableSet.univ Y).run a j (slide hz w) =
      N.reindex (position hz) (measurable_position hz)
        ((settled A h hs hb hw MeasurableSet.univ X).run a j w) := by
  apply N.ext
  intro f
  rw [N.eval_reindex]
  have he := scalar_sample (c := 1) hp
    (reported_expands A h hs hb hw MeasurableSet.univ ha w
      (N.pre (position hz) (measurable_position hz) f))
    (reported_expands A h hs hb hw MeasurableSet.univ ha (slide hz w) f)
    (by simpa only [one_mul] using ht hz a ha hd w f) j
  have hprice : Slot.price G a.val (slide hz w).val = Slot.price G a.val w.val :=
    translate_price (r • embed z) G a.val w.val
  rw [one_mul,hprice] at he
  exact mul_left_cancel₀ (Slot.price_pos ..).ne' he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
