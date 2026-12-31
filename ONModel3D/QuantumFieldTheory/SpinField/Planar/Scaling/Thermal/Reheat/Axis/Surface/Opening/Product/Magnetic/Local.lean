module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar.Arithmetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Local

/-! A real diagonal readout with an identified strong magnetic limit
reduces the physical sector and belongs to the small-window algebra.
The mask of each insertion label is such a readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Loop.Time.Light.Recover
open Equator.Contact.Outer.Multiply.Magnetic
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Footprint (completed patchGerm)
open Recovery.Plane.Local (rectangle)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)
open Equator.Contact.Outer.Multiply.Rows (varying)
local notation "Pattern" => UniqueCFT.Entropy.Pattern
open Equator.Loop.Time.Lower.Surface (fixed_test)
open Equator.Plane (block)
open Redraw (flag)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)
local notation "mag" => Product.Magnetic.j r hS hR hu hv ht he

local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {s : Set (Field 2)} {D E : Set ℂ}
    {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

include hS hR he in
set_option maxHeartbeats 1000000 in
theorem real (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (k : ℕ → ℕ) (f : ∀ p : Index, Pattern (register t D k p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    (hs : Scalar ρ μ π g Prod.fst V (fun p => f p ∘ Entry.observe (register t D k p.1))) :
    Reduces realize M ((varying (register t D k) f hb).read V) := by
  have hLp (p : Index) : MemLp (f p ∘ Entry.observe (register t D k p.1)) 2
      (XY.freeState (β p.1)).toMeasure :=
    MemLp.of_bound ((measurable_of_countable (f p)).comp
      (Entry.measurable_observe _)).aestronglyMeasurable 1
        (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb p _))
  obtain ⟨u,_,hu₂,hu₁,hlim⟩ := Product.Scalar.bounded_limit hs r.mesh r.field hLp
    (show (-1 : ℝ) ≤ 1 by norm_num) (fun p _ => abs_le.mp (hb p _))
  let x := hu₂.toLp u
  have hx₁ : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1 := by
    filter_upwards [hu₂.coeFn_toLp] with ω hω
    rw [show x ω = u ω from hω]
    exact abs_le.mpr (hu₁ ω)
  have hx : Tendsto (fun p : Index => ∫ ξ, (f p (Entry.observe (register t D k p.1)
      (π p.1 ξ)) - x (g ξ))^2 ∂ρ) V (𝓝 0) := by
    refine hlim.congr fun p => integral_congr_ae ?_
    filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp hu₂.coeFn_toLp] with ξ hξ
    change x (g ξ) = u (g ξ) at hξ
    rw [hξ]
    rfl
  have hfst : Tendsto (fun p : Index => p.1) V atTop := (Multiply.Rows.first hv).mono_right hu
  obtain ⟨hx₀,hxe⟩ := Product.observation_support r hS hR hfst hD.bounded
    (W := fun p => f p ∘ Entry.observe (register t D k p.1))
    (fun p => record_measurable he hD k p.1 (f p)) (fun p _ => hb p _) hx
  have hs' := inside_mem r hS hR hu hv ht he hi ho hcyc hc hm (hxe E ho hDE)
  let P := sites t alignedPose D
  let T : Multiply.Rows.Table (Multiply.Rows.low P k) := varying (register t D k) f hb
  let B := region V (Multiply.Rows.patch P) (Multiply.Rows.patch_fit hv P)
  have hT : T.read V ∈ B := Multiply.Rows.low_mem hv T
  have hT' := commutant_on (β := β) hu hv ht hc hD hDE
  have ht' : IsSelfAdjoint (T.read V) := by
    apply T.selfAdjoint
    filter_upwards [Multiply.Rows.fit hv P k] with p hp
    refine ⟨(Multiply.Rows.low_bits hp.1).trans hp.2,?_⟩
    change star (Matrix.diagonal (fun w => (f p w : ℂ))) = Matrix.diagonal _
    simp only [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hΩ : T.read V (realize vac) = realize (magneticPoint mag x) := by
    rw [Surface.Plane.realize_origin]
    exact varying_realize r hS hR hu hv ht he _ f hb hx₀ hx₁ hx
  exact Reduces.of_balanced hcyc ht' (hT' _ hT) (hT' _ (B.mul_mem hT hT)) hΩ hs'

include hS hR he in
set_option maxHeartbeats 1000000 in
theorem mask (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    {Q : Multiply.Rows.Sites} (hq : ∀ i, Q i ⊆ sites t alignedPose D i)
    {I : Type} [DecidableEq I] {L : Field 2 → I}
    (hL : ∀ j, MeasurableSet (L ⁻¹' {j})) (k : ℕ → ℕ)
    (b : ∀ i, Entry.Head (Q i) (sites t alignedPose D i) (k i) → I)
    (hs : Multiply.Rows.Strong (A := Q) (P := sites t alignedPose D) (k := k) ρ π g L b)
    (j : I) : Reduces realize M ((Multiply.Rows.maskTable hq k b j).read V) := by
  let f (p : Index) (w : Pattern (register t D k p.1)) :=
    flag j (b p.1 (Mutual.subsetSplit (Equator.Plane.block_mono (le_refl (k p.1)) (hq p.1)) w))
  have hb (p : Index) (w) : |f p w| ≤ 1 := by
    unfold f flag
    split_ifs <;> norm_num
  have hme : Measurable (fun φ => flag j (L φ)) :=
    Measurable.ite (hL j) measurable_const measurable_const
  have hmem : MemLp (fun φ => flag j (L φ)) 2 μ.toMeasure :=
    mem_unit hme (fun φ => by unfold flag; split_ifs <;> simp)
  let x := hmem.toLp _
  refine real r hS hR hu hv ht he hi hD ho hDE hcyc hc hm k f hb ⟨x,?_⟩
  refine ((hs j).limit.comp ((Multiply.Rows.first hv).mono_right hu)).congr fun p => ?_
  apply integral_congr_ae
  filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp] with ξ hξ
  change x (g ξ) = flag j (L (g ξ)) at hξ
  rw [hξ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
