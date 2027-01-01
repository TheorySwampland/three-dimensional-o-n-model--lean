module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Entry
import Mathlib.Tactic.Linarith

/-! For a fixed graph the high-complexity estimate only needs the
variation of its signed marginal on the remaining raw alphabet. -/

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

def signedMass (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (V : Finset Site) (v : Field 2 → ℝ) (x : ↥V → B) :=
  ∫ ω, (Law.array (fun i : ↥V => P.read ω i.val)).mass x * v ω ∂μ.toMeasure

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem integrable_mass (hv : Integrable v μ.toMeasure) (V : Finset Site) (x : ↥V → B) :
    Integrable (fun ω => (Law.array (fun i : ↥V => P.read ω i.val)).mass x * v ω)
      μ.toMeasure := by
  have hm : Measurable (fun ω => (Law.array (fun i : ↥V => P.read ω i.val)).mass x) :=
    Finset.measurable_fun_prod _ fun i _ => P.measurable i.val (x i)
  refine hv.mono ((hm.aestronglyMeasurable.mul hv.aestronglyMeasurable)) (.of_forall fun ω => ?_)
  rw [norm_mul,Real.norm_of_nonneg (Law.positive ..).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Law.le_one ..)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem joint_sum (hv : Integrable v μ.toMeasure) :
    joint P H g μ a v =
      ∑ x, signedMass P μ (raw A a.seen) v x * masked H g a x := by
  rw [joint]
  simp only [rawValue,Law.mean,sum_mul,mul_right_comm _ (masked _ _ _ _) (v _)]
  rw [integral_finsetSum _ fun x _ => (integrable_mass P hv _ x).mul_const _]
  exact sum_congr rfl fun x _ => integral_mul_const _ _

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem variation (hv : Integrable v μ.toMeasure) (hg : ∀ y, g y ∈ Set.Icc 0 1) :
    |joint P H g μ a v| ≤ ∑ x, |signedMass P μ (raw A a.seen) v x| := by
  rw [joint_sum P g a hv]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  have hx := masked_range (H := H) g a hg x
  rw [abs_mul,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hx.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
