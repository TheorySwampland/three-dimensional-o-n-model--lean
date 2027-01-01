module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Seed

/-! Normalize the real field reading and pass it to the insertion
recursion, keeping the original value at every graph. -/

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
variable {X : Finset Site} {D₀ : ℝ}
    (D : Frontier.Letter.Activation.Record F W η₀ θ D₀ X)
    (tag : W → Label (↥A) B) (v : W → Field 2 → ℝ)
    (hused : ∀ w, (tag w).seen.card ≤ D.used w)
    (hs : ∀ w, ∃ u r : ℝ, u ≤ 2 ∧ Acceleration.Support.Carrier F u r X (D.graph w))
    (hg : ∀ y, g y ∈ Set.Icc 0 1)

include t hl hd hused hs hg in
theorem seed (ha : η₀.val < a₀.val) (hb : a₀.val < θ.val) (hc : 0 < c)
    (hn : D.Natural)
    (hm : Measurable fun w => joint P ρ.kernel g μ (tag w) (v w))
    (hv : ∀ w, Branches F η₀ c μ (D.graph w) (v w)) :
    ∃ f : Table.Map W,
      (∀ w, Slot.price F η₀.val (D.graph w) * f w = joint P ρ.kernel g μ (tag w) (v w)) ∧
      (D.tighten ha hb).Test (D.evolution (D.seed f)) c μ.toMeasure (signals P L ρ.kernel A) g := by
  let y := fun w => joint P ρ.kernel g μ (tag w) (v w)
  have he : ∀ w, Pairing.Realized F η₀ c μ.toMeasure (signals P L ρ.kernel A) g (D.used w)
      (fun _ : Fin 1 => D.graph w) (y w) :=
    fun w => realize_entry P t g (tag w) hl hd (hused w) (hv w)
  let f := table D y hm hs hg he
  exact ⟨f,table_price D y hm hs hg he,
    D.seed_test ha hb f hn hc hs (ready D y hm hs hg he ha.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
