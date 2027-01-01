module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Central

/-! Read the full exterior variation from one magnetic cylinder estimate on a common region for all unactivated windows. -/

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

open QFTInfra.Foundation (Point)
open Translation.Placement (ancestor finer Decoder Index Outer)

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem signed_of_windows {C : Type} [Fintype C] {n i N : ℕ}
    {R : Reader C} {Δ : ℝ} {b₀ : Decoder Index B} {d : Outer μ R i N Z}
    (ht : ∀ (J : Finset ↥A) z, z ∈ raw A J → ancestor m n z ∈ box N)
    (hm : ∀ J x, Measurable fun w => p J w x)
    (he : ∀ w : Fiber F u r X, w.val = empty → ∀ x, p ∅ w x =
      signedMass (finer Δ m n d b₀) μ (raw A ∅) 1 x)
    (hv : ∀ J (w : Fiber F u r X), ∃ (O : Set (Point 2)) (v : Field 2 → ℝ),
      (∀ z ∈ raw A J, pixelCell m n z ⊆ O) ∧
      Measurable v ∧ (∀ ω, |v ω| ≤ exp (c * complexity w.val)) ∧
      (∀ x, p J w x = signedMass (finer Δ m n d b₀) μ (raw A J) v x) ∧
      CylinderBound μ O v (bareCost F w.val)) :
    Signed (finer Δ m n d b₀) μ c p := by
  refine ⟨hm,?_,?_,he⟩
  · intro J w
    obtain ⟨O,v,ho,hi,hb,ha,hh⟩ := hv J w
    have hu : MemLp v 2 μ.toMeasure := MemLp.of_bound hi.aestronglyMeasurable
      (exp (c * complexity w.val)) (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hb ω))
    rw [funext ha]
    exact CylinderBound.total _ hh hu (watches_pixels (ht J) ho)
  intro J w
  obtain ⟨_,v,_,hi,hb,ha,_⟩ := hv J w
  exact ⟨v,hi,hb,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
