module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Complex

/-! Locality of bounded complex diagonal weights follows from the
two real magnetic limits. The uniform bound can be arbitrary. -/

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
theorem complex (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (k : ℕ → ℕ) (T : Multiply.Rows.Table (Multiply.Rows.low (sites t alignedPose D) k))
    (f : ∀ p : Index, Pattern (register t D k p.1) → ℂ)
    (hT : ∀ p, T.matrix p = Matrix.diagonal (f p))
    (hs : ComplexScalar ρ μ π g V (fun p => f p ∘ Entry.observe (register t D k p.1))) :
    Reduces realize M (T.read V) := by
  obtain ⟨C,hC,hf⟩ := T.diagonal_bound (f := f) hT
  have bound {x : ℝ} (hx : |x| ≤ C) : |C⁻¹ * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC,mul_one]
    exact hx
  have hr (p : Index) (w) := bound ((Complex.abs_re_le_norm (f p w)).trans (hf p w))
  have him (p : Index) (w) := bound ((Complex.abs_im_le_norm (f p w)).trans (hf p w))
  have hLp (u : ℂ → ℝ) (h : ∀ z, |u z| ≤ ‖z‖) (p : Index) :
      MemLp (fun σ => u (f p (Entry.observe (register t D k p.1) σ))) 2 (XY.freeState (β p.1)).toMeasure := by
    have hme : Measurable ((u ∘ f p) ∘ Entry.observe (register t D k p.1)) :=
      (measurable_of_countable _).comp (Entry.measurable_observe _)
    exact MemLp.of_bound hme.aestronglyMeasurable C
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le ((h _).trans (hf p _)))
  rw [T.read_parts (register_fit hv t D k) hT hC hr him]
  refine Reduces.add (Reduces.smul ?_ _) (Reduces.smul ?_ _)
  · exact real r hS hR hu hv ht he hi hD ho hDE hcyc hc hm k _ hr
      (Product.Scalar.smul hs.re r.mesh r.field (hLp _ Complex.abs_re_le_norm) C⁻¹)
  · exact real r hS hR hu hv ht he hi hD ho hDE hcyc hc hm k _ him
      (Product.Scalar.smul hs.im r.mesh r.field (hLp _ Complex.abs_im_le_norm) C⁻¹)

include hS hR he in
theorem real_diagonal (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (k : ℕ → ℕ) (T : Multiply.Rows.Table (Multiply.Rows.low (sites t alignedPose D) k))
    (f : ∀ p : Index, Pattern (register t D k p.1) → ℝ)
    (hT : ∀ p, T.matrix p = Matrix.diagonal (fun w => (f p w : ℂ)))
    (hs : Scalar ρ μ π g Prod.fst V (fun p => f p ∘ Entry.observe (register t D k p.1))) :
    Reduces realize M (T.read V) :=
  complex r hS hR hu hv ht he hi hD ho hDE hcyc hc hm k T
    (fun p w => (f p w : ℂ)) hT ⟨hs,Multiply.Scalar.const r.field 0⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
