module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Separate

/-! A Borel table of signed raw probabilities defines the order-zero test. Its field representatives are chosen only one graph at a time. -/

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

open Frontier.Letter
open Frontier.Letter.Activation.Label (State)
open Frontier.Letter.Pairing (Two complexity)
open Acceleration.Support (Fiber)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Real (exp)
variable {X : Finset Site} {u r : ℝ}
    (p : ∀ J : Finset ↥A, Fiber F u r X → (↥(raw A J) → B) → ℝ)
    (hg : ∀ y, g y ∈ Set.Icc 0 1) (hF : 1 ≤ F.cost)

def signedRead (H : Word B m → Law B) (g : (↥A → B) → ℝ)
    (p : ∀ J : Finset ↥A, Fiber F u r X → (↥(raw A J) → B) → ℝ)
    (w : State (↥A) B F u r X) : ℝ :=
  ∑ x, p w.1.seen w.2 x * masked H g w.1 x

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem signed_measurable (hm : ∀ J x, Measurable fun w => p J w x) :
    Measurable (signedRead H g p) := by
  refine measurable_from_prod_countable_right fun a => ?_
  change Measurable (fun w => ∑ x, p a.seen w x * masked H g a x)
  exact Finset.measurable_fun_sum _ fun x _ => (hm a.seen x).mul_const (masked H g a x)

structure Signed (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2) (c : ℝ)
    (p : ∀ J : Finset ↥A, Fiber F u r X → (↥(raw A J) → B) → ℝ) : Prop where
  measured : ∀ J x, Measurable fun w => p J w x
  high : ∀ J w, ∑ x, |p J w x| ≤ bareCost F w.val
  low : ∀ J w, ∃ v, Measurable v ∧ (∀ ω, |v ω| ≤ exp (c * complexity w.val)) ∧
    ∀ x, p J w x = signedMass P μ (raw A J) v x
  origin : ∀ w : Fiber F u r X, w.val = empty → ∀ x, p ∅ w x = signedMass P μ (raw A ∅) 1 x

variable {P p} (h : Signed (A := A) (F := F) (u := u) (r := r) (X := X) P μ c p)
include h

include t hl hd hg hF in
theorem Signed.bound (η : Wide) (w : State (↥A) B F u r X) :
    Two F η c μ.toMeasure (signals P L ρ.kernel A) g w.1.seen.card w.2.val
      (signedRead ρ.kernel g p w) := by
  obtain ⟨v,hi,hv,he⟩ := h.low w.1.seen w.2
  have hu : Integrable v μ.toMeasure :=
    (integrable_const (μ := μ.toMeasure) (exp (c * complexity w.2.val))).mono'
      hi.aestronglyMeasurable (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hv ω)
  have hq : signedRead ρ.kernel g p w = joint P ρ.kernel g μ w.1 v := by
    rw [joint_sum P g w.1 hu,signedRead,← funext he]
  rw [hq]
  exact separate P t g w.1 hl hd hF η le_rfl hg hv he hi (h.high _ _)

include t hl hd in
theorem Signed.initial (w : State (↥A) B F u r X)
    (hw : w.1.seen.card = 0) (he : w.2.val = empty) :
    signedRead ρ.kernel g p w = ∫ ω, (Law.array (signals P L ρ.kernel A ω)).mean g ∂μ.toMeasure := by
  have hh : ∀ x, p w.1.seen w.2 x = signedMass P μ (raw A w.1.seen) 1 x := by
    rw [card_eq_zero.mp hw]
    exact h.origin w.2 he
  have hu : Integrable (1 : Field 2 → ℝ) μ.toMeasure := integrable_const _
  rw [signedRead,funext hh,← joint_sum P g w.1 hu,realize_scalar P t g w.1 hl hd]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Pi.one_apply,mul_one]
  exact congrArg _ (funext fun y => congrArg g (funext fun i =>
    by simp only [UniqueCFT.Report.splice,card_eq_zero.mp hw,notMem_empty,ite_false]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
