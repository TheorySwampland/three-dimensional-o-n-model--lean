module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Entry

/-! Recover a fixed activated field reading on its original sample.
When the graph is empty and no site is activated this reading is
precisely the unaltered base expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open MeasureTheory StatisticalMechanics Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Frontier (Ordered)
open Frontier.Letter.Physical
open Frontier.Letter.Physical.TreeLaw (pack unpack data term)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A S : Finset L.Index} {α β : ℝ}
    {H : Word B m → Law B} {x y : ↥L.leaf → Word B m}
    {f : (L.Index → B) → ℝ}
variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {r : Experiment.Rows L B}
    {η : Pattern 2 L.region}
open Critical
open Experiment.Reading (regroup)
open Recovery.Layer.Band.Tree (child)

open TreeLaw (fixedRows factor signals)
open Frontier.Letter.Physical.Window (touching touch_iff)

variable {k : ℕ} {Z : Finset Site} (P : Reference.Sensor (Field 2) B)
    (t : Balance.Track B ρ J b G)

open UniqueCFT.Report (splice)
open Frontier.Letter.Activation (Label)
variable (g : (↥A → B) → ℝ) (a : Label (↥A) B)
    (hl : L.Separate)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))

open Network Network.Flow Network.Diagram
open Precision.Forest (Second picture reading absolute)
open Frontier.Letter.Pairing (Limited Realized)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η₀ θ a₀ : Wide} {c : ℝ} {μ : FieldLaw 2}

open Frontier.Letter.Pairing (rate complexity)
open Real (exp)
variable {w : Flow.Family} {v : Field 2 → ℝ} {l : ℕ}

include t hl hd in
theorem realize_scalar (v : Field 2 → ℝ) :
    joint P ρ.kernel g μ a v =
      ∫ ω, (Law.array (signals P L ρ.kernel A ω)).mean (fun u => g (splice a.seen a.value u))
        * v ω ∂μ.toMeasure := by
  exact integral_congr_ae (.of_forall fun ω => congrArg (· * v ω) (raw_eq P t g a hl hd ω))

include t hl hd in
theorem vacuum {q : Law (↥A → B)} {κ₁ : ℝ}
    (hq : Frontier.Letter.Base μ.toMeasure (signals P L ρ.kernel A) q κ₁)
    (ha : a.seen.card = 0) (hv : v =ᵐ[μ.toMeasure] 1) :
    joint P ρ.kernel g μ a v = q.mean g := by
  rw [realize_scalar P t g a hl hd,← hq.table]
  refine integral_congr_ae ?_
  filter_upwards [hv] with ω h
  rw [h,Pi.one_apply,mul_one]
  exact congrArg _ (funext fun u => congrArg g (funext fun i =>
    by simp only [UniqueCFT.Report.splice,card_eq_zero.mp ha,notMem_empty,ite_false]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
