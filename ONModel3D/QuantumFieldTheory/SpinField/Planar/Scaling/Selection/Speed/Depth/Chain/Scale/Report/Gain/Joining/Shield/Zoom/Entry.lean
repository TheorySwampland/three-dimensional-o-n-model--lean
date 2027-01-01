module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Report

/-! Read each graph against the same field as the remaining
single-letter sample. No conditional marginal on the price words
is used in this pairing. -/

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

def Branches (F : Frame κ) (η₀ : Wide) (c : ℝ) (μ : FieldLaw 2)
    (w : Flow.Family) (v : Field 2 → ℝ) : Prop :=
  ∃ (R K : ℝ) (Y : Precision.Forest.Layout Volume.Space (Field 2))
    (u : Branch (form (kinds w)) → Field 2 → ℝ),
    Precision.Forest.Control F.protect F.ratio.val R F.cost K (markPrice F.ratio.val)
      (η₀.val*gapRate F.ratio.val) ∧
    Second μ.toMeasure Y.leg ∧ Second μ.toMeasure Y.gap ∧
    Precision.Forest.Tree Y μ.toMeasure F.protect F.ratio.val R F.cost K (markPrice F.ratio.val)
      (η₀.val*gapRate F.ratio.val) (picture w) (absolute u) ∧
    Integrable (reading F.protect F.ratio.val (picture w) (absolute u) none) μ.toMeasure ∧
    Limited F.protect F.ratio.val c w u ∧
    v =ᵐ[μ.toMeasure] reading F.protect F.ratio.val (picture w) u none

def joint (P : Reference.Sensor (Field 2) B) (H : Word B m → Law B) (g : (↥A → B) → ℝ)
    (μ : FieldLaw 2) (a : Label (↥A) B) (v : Field 2 → ℝ) :=
  ∫ ω, rawValue P H g a ω * v ω ∂μ.toMeasure

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem joint_measurable {tag : W → Label (↥A) B} {v : W → Field 2 → ℝ}
    (ht : Measurable tag) (hv : Measurable (Function.uncurry v)) :
    Measurable fun w => joint P H g μ (tag w) (v w) := by
  have hh : Measurable (fun p : Label (↥A) B × Field 2 => rawValue P H g p.1 p.2) :=
    measurable_from_prod_countable_right fun i => raw_measurable P g i H
  exact ((hh.comp ((ht.comp measurable_fst).prodMk measurable_snd)).mul hv).stronglyMeasurable.integral_prod_right'.measurable

include t hl hd in
theorem realize_entry {w : Flow.Family} {v : Field 2 → ℝ} {l : ℕ}
    (ha : a.seen.card ≤ l) (h : Branches F η₀ c μ w v) :
    Realized F η₀ c μ.toMeasure (signals P L ρ.kernel A) g l (fun _ : Fin 1 => w)
      (joint P ρ.kernel g μ a v) := by
  obtain ⟨R,K,Y,u,hc,hl₀,hg,ht,hi,hu,hv⟩ := h
  refine ⟨a.seen,a.value,R,K,Y,fun _ => u,ha,hc,hl₀,hg,fun _ => ht,?_,fun _ => hu,?_⟩
  · simpa only [Fintype.prod_unique] using hi
  rw [joint,Precision.Forest.entry,Fintype.prod_unique]
  refine integral_congr_ae ?_
  filter_upwards [hv] with ω ho
  exact congrArg₂ (· * ·) (raw_eq P t g a hl hd ω) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
