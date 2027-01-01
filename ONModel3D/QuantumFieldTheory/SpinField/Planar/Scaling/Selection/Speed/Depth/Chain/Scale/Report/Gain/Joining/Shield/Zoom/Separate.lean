module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.GraphCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Two

/-! The low and high bounds can now use separate field representatives.
Equality of their signed raw-letter marginals suffices. -/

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

open Frontier.Letter.Pairing (Small Two)

include t hl hd in
theorem small (hF : 1 ≤ F.cost) (η₀ : Wide) (ha : a.seen.card ≤ l)
    (hv : ∀ ω, |v ω| ≤ exp (c*complexity w)) :
    Frontier.Letter.Pairing.Small F η₀ c μ.toMeasure (signals P L ρ.kernel A) g l w (joint P ρ.kernel g μ a v) :=
  ⟨a.seen,a.value,v,ha,realize_scalar P t g a hl hd v,
    fun ω => (hv ω).trans (bare_low hF η₀ c w)⟩

include t hl hd in
theorem separate (hF : 1 ≤ F.cost) (η₀ : Wide) (ha : a.seen.card ≤ l)
    (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (hv : ∀ ω, |v ω| ≤ exp (c*complexity w))
    {p : (↥(raw A a.seen) → B) → ℝ}
    (h : ∀ x, p x = signedMass P μ (raw A a.seen) v x)
    (hi : Measurable v) (hp : ∑ x, |p x| ≤ bareCost F w) :
    Two F η₀ c μ.toMeasure (signals P L ρ.kernel A) g l w (joint P ρ.kernel g μ a v) := by
  have hu : Integrable v μ.toMeasure :=
    (integrable_const (μ := μ.toMeasure) (exp (c*complexity w))).mono' hi.aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hv ω)
  refine ⟨(variation P g a hu hg).trans ?_,small P t g a hl hd hF η₀ ha hv⟩
  rw [← funext h]
  exact hp.trans (bare_high F η₀ w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
