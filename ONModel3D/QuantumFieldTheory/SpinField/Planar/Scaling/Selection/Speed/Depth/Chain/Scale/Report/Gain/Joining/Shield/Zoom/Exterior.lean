module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cylinder
import Mathlib.Tactic.NormNum

/-! The sign of the entire raw marginal is a single bounded exterior
reading. Its estimate has no factor depending on the raw alphabet. -/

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

open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (info)
variable {O : Set (Point 2)} {V : Finset Site} {C : ℝ} {v : Field 2 → ℝ}

def Watches (P : Reference.Sensor (Field 2) B) (V : Finset Site) (O : Set (Point 2)) :=
  ∀ i ∈ V, ∀ x, Measurable[info O] fun ω => (P.read ω i).mass x

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Watches.measurable {P : Reference.Sensor (Field 2) B}
    (h : Watches P V O) (u : (↥V → B) → ℝ) :
    Measurable[info O] (fun ω => (Law.array fun i : ↥V => P.read ω i.val).mean u) := by
  let : MeasurableSpace (Field 2) := info O
  exact Finset.measurable_fun_sum _ fun y _ => (Finset.measurable_fun_prod _ fun i _ =>
    h i.val i.property (y i)).mul_const _

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem signed_trial (hv : Integrable v μ.toMeasure) (u : (↥V → B) → ℝ) :
    (∫ ω, (Law.array fun i : ↥V => P.read ω i.val).mean u * v ω ∂μ.toMeasure) =
      ∑ x, signedMass P μ V v x * u x := by
  simp only [Law.mean,sum_mul,mul_right_comm _ (u _) (v _)]
  rw [integral_finsetSum _ fun x _ => (integrable_mass P hv _ x).mul_const _]
  exact sum_congr rfl fun x _ => integral_mul_const _ _

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem CylinderBound.total (h : CylinderBound μ O v C) (hv : MemLp v 2 μ.toMeasure)
    (ho : Watches P V O) :
    ∑ x, |signedMass P μ V v x| ≤ C := by
  let u := fun x => if 0 ≤ signedMass P μ V v x then (1:ℝ) else -1
  have hu (x) : |u x| ≤ 1 := by unfold u; split <;> norm_num
  have hm (ω) : |(Law.array fun i : ↥V => P.read ω i.val).mean u| ≤ 1 := by
    let q := Law.array fun i : ↥V => P.read ω i.val
    exact abs_le.mpr ⟨(q.mean_const _).symm.le.trans
      (q.mean_mono fun i => (abs_le.mp (hu i)).1),
      (q.mean_mono fun i => (abs_le.mp (hu i)).2).trans_eq (q.mean_const _)⟩
  have hb := h.transfer hv (ho.measurable u) hm
  rw [signed_trial P (hv.integrable one_le_two) u] at hb
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ((le_abs_self _).trans hb)
  dsimp only [u]
  split
  · rename_i hi
    rw [abs_of_nonneg hi,mul_one]
  rename_i hi
  rw [abs_of_neg (lt_of_not_ge hi),mul_neg_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
