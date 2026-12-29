module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Linear

/-! Locality of bounded complex diagonal weights follows from the
two real magnetic limits. The uniform bound can be arbitrary. -/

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

structure ComplexScalar (ρ : Measure Ξ) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (V : Ultrafilter Index)
    (f : Index → Config → ℂ) : Prop where
  re : Scalar ρ μ π g Prod.fst V (fun p σ => (f p σ).re)
  im : Scalar ρ μ π g Prod.fst V (fun p σ => (f p σ).im)

theorem register_fit (hv : (V : Filter Index) ≤ mesh U)
    (t : ℕ → ℝ) (D : Set ℂ) (k : ℕ → ℕ) :
    ∀ᶠ p in V, register t D k p.1 ⊆ Patch.total p :=
  (Rows.fit hv (sites t alignedPose D) k).mono fun _ hp => (Rows.low_bits hp.1).trans hp.2

include hS ha hl hn he in
set_option maxHeartbeats 1000000 in
theorem complex (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (k : ℕ → ℕ) (T : Rows.Table (Rows.low (sites t alignedPose D) k))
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
      MemLp (fun σ => u (f p (Entry.observe (register t D k p.1) σ))) 2 ν.toMeasure := by
    have hme : Measurable ((u ∘ f p) ∘ Entry.observe (register t D k p.1)) :=
      (measurable_of_countable _).comp (Entry.measurable_observe _)
    exact MemLp.of_bound hme.aestronglyMeasurable C
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le ((h _).trans (hf p _)))
  rw [T.read_parts (register_fit hv t D k) hT hC hr him]
  refine Reduces.add (Reduces.smul ?_ _) (Reduces.smul ?_ _)
  · exact real r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm k _ hr
      (hs.re.smul r.mesh r.field (hLp _ Complex.abs_re_le_norm) C⁻¹)
  · exact real r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm k _ him
      (hs.im.smul r.mesh r.field (hLp _ Complex.abs_im_le_norm) C⁻¹)

include hS ha hl hn he in
theorem real_diagonal (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (k : ℕ → ℕ) (T : Rows.Table (Rows.low (sites t alignedPose D) k))
    (f : ∀ p : Index, Pattern (register t D k p.1) → ℝ)
    (hT : ∀ p, T.matrix p = Matrix.diagonal (fun w => (f p w : ℂ)))
    (hs : Scalar ρ μ π g Prod.fst V (fun p => f p ∘ Entry.observe (register t D k p.1))) :
    Reduces realize M (T.read V) :=
  complex r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm k T
    (fun p w => (f p w : ℂ)) hT ⟨hs,Scalar.const r.field 0⟩

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
