module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Unseen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Label
public import UniqueCFT.Lattice.Report.Local

/-! Evaluate the untouched letters on their original single-site
alphabet. Prescribed coordinates enter the test as constants. -/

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

omit [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem splice_uses : Ordered.Uses (unseen A a.seen) (fun w : L.Index → B =>
    g (splice a.seen a.value (A.restrict w))) := by
  intro x y he
  refine congrArg g (funext fun i => ?_)
  by_cases h : i ∈ a.seen
  · simp only [UniqueCFT.Report.splice,ite_eq_left h]
  simp only [UniqueCFT.Report.splice,ite_eq_right h]
  exact he i.val (in_unseen h)

def masked (H : Word B m → Law B) (g : (↥A → B) → ℝ) (a : Label (↥A) B)
    (y : ↥(raw A a.seen) → B) :=
  integrate H (L := L) (fun w => g (splice a.seen a.value (A.restrict w)))
    (extend L _ y)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem masked_range (hg : ∀ x, g x ∈ Set.Icc α β) (y : ↥(raw A a.seen) → B) :
    masked H g a y ∈ Set.Icc α β :=
  range_integrate (fun _ => hg _)

def rawValue (P : Reference.Sensor (Field 2) B) (H : Word B m → Law B)
    (g : (↥A → B) → ℝ) (a : Label (↥A) B) (ω : Field 2) :=
  (Law.array (fun i : ↥(raw A a.seen) => P.read ω i.val)).mean (masked H g a)

include t hl hd in
theorem raw_eq (ω : Field 2) :
    rawValue P ρ.kernel g a ω =
      (Law.array (signals P L ρ.kernel A ω)).mean (fun y => g (splice a.seen a.value y)) := by
  refine (sample (η := Cut.neutral L) P t (unseen_closed A a.seen) (splice_uses g a) rfl ω).symm.trans ?_
  exact (Cut.independent hl t (fixedRows P L ρ.kernel ω) (Cut.neutral L) hd).image.mean
    (fun y => g (splice a.seen a.value y))

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem raw_measurable (H : Word B m → Law B) : Measurable (rawValue P H g a) :=
  Finset.measurable_fun_sum _ fun y _ => (Finset.measurable_fun_prod _ fun i _ =>
    P.measurable i.val (y i)).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
