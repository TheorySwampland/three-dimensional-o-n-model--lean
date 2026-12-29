module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar

/-! A real diagonal readout with an identified strong magnetic limit
reduces the physical sector and belongs to the small-window algebra.
The mask of each insertion label is such a readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Plane (block)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Contact (sampledInformation)
open Rows (varying)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {D E : Set ℂ}

abbrev register (t : ℕ → ℝ) (D : Set ℂ) (k : ℕ → ℕ) (i : ℕ) :=
  block (k i) (sites t alignedPose D i)

include he in
theorem record_measurable (hD : Sweep.Window D) (k : ℕ → ℕ)
    {β : Type*} [MeasurableSpace β] (i : ℕ) (f : Pattern (register t D k i) → β) :
    Measurable[sampledInformation (a i) D] (f ∘ Entry.observe (register t D k i)) := by
  rw [sampledInformation_aligned he hD i]
  refine (measurable_of_countable f).comp ((comap_measurable _).mono ?_ le_rfl)
  rw [Entry.observe_comap]
  exact Entry.table_le_seen _ _

include hS ha hl hn he in
set_option maxHeartbeats 1000000 in
theorem real (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (k : ℕ → ℕ) (f : ∀ p : Index, Pattern (register t D k p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    (hs : Scalar ρ μ π g Prod.fst V (fun p => f p ∘ Entry.observe (register t D k p.1))) :
    Reduces realize M ((varying (register t D k) f hb).read V) := by
  obtain ⟨x,hx⟩ := hs
  have hfst : Tendsto (fun p : Index => p.1) V atTop := (Rows.first hv).mono_right hu
  obtain ⟨hx₀,hxe⟩ := observation_support r hν hS ha hl hn hfst hD.bounded
    (W := fun p => f p ∘ Entry.observe (register t D k p.1))
    (fun p => record_measurable he hD k p.1 (f p)) (fun p _ => hb p _) hx
  have hs' := inside_mem r hν hS ha hl hn hu hv ht he hi ho hcyc hc hm (hxe E ho hDE)
  let P := sites t alignedPose D
  let T : Rows.Table (Rows.low P k) := varying (register t D k) f hb
  let B := region V (Rows.patch P) (Rows.patch_fit hv P)
  have hT : T.read V ∈ B := Rows.low_mem hv T
  have hT' := commutant_on hν hu hv ht hc hD hDE
  have ht' : IsSelfAdjoint (T.read V) := by
    apply T.selfAdjoint
    filter_upwards [Rows.fit hv P k] with p hp
    refine ⟨(Rows.low_bits hp.1).trans hp.2,?_⟩
    change star (Matrix.diagonal (fun w => (f p w : ℂ))) = Matrix.diagonal _
    simp only [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hΩ : T.read V (realize vac) = realize (magneticPoint mag x) := by
    rw [Loop.Time.Light.Plane.realize_origin]
    exact Rows.varying_realize r hν hS ha hl hn hu hv ht he _ f hb hx₀ hx
  exact Reduces.of_balanced hcyc ht' (hT' _ hT) (hT' _ (B.mul_mem hT hT)) hΩ hs'

include hS ha hl hn he in
set_option maxHeartbeats 1000000 in
theorem mask (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    {Q : Rows.Sites} (hq : ∀ i, Q i ⊆ sites t alignedPose D i)
    {I : Type} [DecidableEq I] {L : Field 2 → I}
    (hL : ∀ j, MeasurableSet (L ⁻¹' {j})) (k : ℕ → ℕ)
    (b : ∀ i, Entry.Head (Q i) (sites t alignedPose D i) (k i) → I)
    (hs : Rows.Strong (A := Q) (P := sites t alignedPose D) (k := k) ρ π g L b)
    (j : I) : Reduces realize M ((Rows.maskTable hq k b j).read V) := by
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
  refine real r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm k f hb ⟨x,?_⟩
  refine ((hs j).limit.comp ((Rows.first hv).mono_right hu)).congr fun p => ?_
  apply integral_congr_ae
  filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp] with ξ hξ
  change x (g ξ) = flag j (L (g ξ)) at hξ
  rw [hξ]
  rfl

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
