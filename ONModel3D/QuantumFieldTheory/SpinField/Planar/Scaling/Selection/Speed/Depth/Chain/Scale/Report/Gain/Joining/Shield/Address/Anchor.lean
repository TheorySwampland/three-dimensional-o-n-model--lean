module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Visit

/-! Any centered kernel with these visits recovers the same visited law after relocation, independently of the exterior dummy label. -/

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
    (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000
open Filter
open scoped Topology
open Acceleration
open Acceleration.Support (slide)
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate_price)
open Scaling.Selection.Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision.Seed (relabel transmit)
variable {ι₀ : Type*} {l : Filter ι₀} [l.NeBot] {p : ι₀ → ℝ} {H : ℝ}
    (hp : Tendsto p l (𝓝[≠] 0)) {δ : ℝ}
open Precision.Seed.Bare (centered restore back)
open Precision.Count (Connected)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem return_visit {z : Site} (hz : Register.shift z X = Y)
    {B : ℝ} (D : Bare F u r X a₀ θ B) (a : Wide) (i : ℕ) (w : Mark F u r X) :
    (D.relocate hz).visit a i (relabel hz w) = transmit hz (D.visit a i w) := by
  exact (show Bare.Covariant hz D (D.relocate hz) from D.relocate_run hz).visit_slide a i w

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem return_mark {z : Site} (hz : Register.shift z X = Y) (w : Mark F u r Y) :
    relabel hz (relabel (back hz) w) = w := by
  refine Prod.ext ?_ (Bare.back_slide hz w.2)
  change Register.shift z (Register.shift (-z) w.1) = w.1
  simpa only [neg_neg] using Register.shift_cancel (-z) w.1

local notation "P" => E A h hs hb hw δ MeasurableSet.univ

include hp in
theorem rooted_visit (hδ : u+δ ≤ r) (ht : Translates (θ := θ) e s v u r b δ l p)
    {B : ℝ} (D : Bare.Rooted G u r H a₀ θ B)
    (hD : ∀ X hx h₀ (a : Wide), a₀.val ≤ a.val → a.val ≤ θ.val → ∀ j w,
      (D.kernel X hx h₀).visit a j w = (P X).visit a j w)
    (hx : Connected H X) {a : Wide} (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val)
    (j : ℕ) (w : Mark G u r X) :
    (D.atSupport X hx).visit a j w = (P X).visit a j w := by
  let hz := restore X
  let y := relabel (back hz) w
  have hy : relabel hz y = w := return_mark hz w
  rw [← hy,Bare.Rooted.atSupport,return_visit]
  have h₁ := hD (centered X) (Register.shifted hx (-Register.anchor X))
    (Bare.anchor_centered hx.1) a ha hd j y
  exact (congrArg (transmit hz) h₁).trans
    (spatial_visit A h hs hb hw hp hδ ht hz ha hd j y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
