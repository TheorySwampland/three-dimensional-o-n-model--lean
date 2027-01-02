module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Translation

/-! Identify the support-indexed rooted program with the same fixed-center insertion read on the original, untranslated support. -/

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
variable (ht : Translates (θ := θ) e s v u r b l p)

include hp ht
theorem rooted_run (hx : Connected H X)
    (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val) (j : ℕ) (w : Fiber G u r X) :
    ((rooted A h hs hb hw H).atSupport X hx).run a j w =
      (settled A h hs hb hw MeasurableSet.univ X).run a j w := by
  change N.reindex (position (restore X)) (measurable_position (restore X))
    ((settled A h hs hb hw MeasurableSet.univ (centered X)).run a j
      (slide (back (restore X)) w)) = _
  rw [← spatial_run A h hs hb hw hp ht (restore X) ha hd,Bare.back_slide]

theorem rooted_natural (hx : Connected H X) :
    ((rooted A h hs hb hw H).atSupport X hx).Natural := by
  intro a a' ha haa hd j w
  rw [rooted_run A h hs hb hw hp ht hx (ha.trans haa) hd,
    rooted_run A h hs hb hw hp ht hx ha (haa.trans hd)]
  exact settled_natural A h hs hb hw MeasurableSet.univ X a a' ha haa hd j w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
