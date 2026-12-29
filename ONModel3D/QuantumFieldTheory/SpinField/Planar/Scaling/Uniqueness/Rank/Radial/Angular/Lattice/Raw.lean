module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Blend
import Mathlib.Tactic.FieldSimp

/-! The incoming cosine has no cylindrical weight at the initial cut.
Antisymmetrizing its two fixed placements cancels its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

def raw (K : Kernel 2) (Δ : ℝ) (a : Sheet)
    (z : Config 2 n) (q : Fin n → Bool) (w : Config 2 m) (p : Fin m → Bool) :=
  (Real.sqrt 2)⁻¹ •
    (Double.simple (cosine K Δ z q) (Initial.join K Δ p a.q w a.z) -
      Double.simple (Initial.join K Δ q a.q z a.z) (cosine K Δ w p))

private theorem cancel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w x y c : ℝ) (hc : 0 < c) (U V A B : H) :
    ((Real.sqrt 2)⁻¹ * c⁻¹) •
      (w • Double.simple (x • U) ((y*c) • B) - w • Double.simple ((x*c) • A) (y • V)) =
    (w * (x*y)) • ((Real.sqrt 2)⁻¹ • (Double.simple U B - Double.simple A V)) := by
  simp only [Double.simple,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    UniformSpace.Completion.coe_smul,smul_sub,smul_smul]
  congr 2 <;> field_simp

namespace Packet

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    (P : Packet α μ) (a : Sheet)

def unscaled (K : Kernel 2) (Δ : ℝ) (x : X) :=
  (P.weight x * ((P.left.sheet x).mass Δ * (P.right.sheet x).mass Δ)) •
    raw K Δ a (P.left.z x) P.left.q (P.right.z x) P.right.q

variable (ha : P.left.Apart (Track.fixed α a Unit))
    (hb : P.right.Apart (Track.fixed α a Unit))

theorem unscaled_eq (g : Geometry K Δ) (x : X) :
    P.unscaled a K Δ x = ((Real.sqrt 2)⁻¹ * (a.mass Δ)⁻¹) •
      (P.paired empty a P.left.empty_apart hb K Δ x -
        P.paired a empty ha P.right.empty_apart K Δ x) := by
  rw [unscaled,raw,paired,paired,
    P.left.blend_empty _ g,P.right.blend_empty _ g,
    P.left.blend_eq,P.right.blend_eq,Sheet.value_eq,Sheet.value_eq]
  exact (cancel _ _ _ _ (sheet_mass_pos Δ a) _ _ _ _).symm

variable [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]

include ha hb in
theorem unscaled_image (r : Mesh ν K Δ α) (g : Geometry K Δ) :
    Integrable (P.unscaled a K Δ) μ ∧
      ((∫ x, P.unscaled a K Δ x ∂μ),fun ξ => base Δ a ξ * P.read ξ) ∈ Image K Δ α := by
  obtain ⟨hl,hl'⟩ := P.stamp r g empty a P.left.empty_apart hb
  obtain ⟨hr,hr'⟩ := P.stamp r g a empty ha P.right.empty_apart
  let c := (Real.sqrt 2)⁻¹ * (a.mass Δ)⁻¹
  have hm := (Image K Δ α).smul_mem c ((Image K Δ α).sub_mem hl' hr')
  refine ⟨((hl.sub hr).smul c).congr (.of_forall fun x => (P.unscaled_eq a ha hb g x).symm),?_⟩
  simp_rw [P.unscaled_eq a ha hb g]
  rw [integral_smul,integral_sub hl hr]
  convert hm using 1
  apply Prod.ext
  · rfl
  funext ξ
  change base Δ a ξ * P.read ξ = c • (tensor (ξ.read empty) (ξ.read a) * P.read ξ -
    tensor (ξ.read a) (ξ.read empty) * P.read ξ)
  rw [base,empty_read,smul_mul_assoc,sub_mul]

end Packet

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
