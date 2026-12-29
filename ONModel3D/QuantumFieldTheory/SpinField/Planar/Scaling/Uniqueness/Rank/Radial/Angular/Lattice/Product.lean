module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Stack

/-! The four charge orientations share their parameter space. Their
finite sum commutes with each integral, in both representations. -/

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

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}

private def quarters {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Bool → Bool → H) :=
  (1/4:ℝ) • ((f false false + f false true) + (f true false + f true true))

omit [TopologicalSpace X] in
private theorem integral_quarters {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Bool → Bool → X → H} {F : X → H}
    (hf : ∀ a b, Integrable (f a b) μ)
    (he : ∀ x, F x = quarters (fun a b => f a b x)) :
    Integrable F μ ∧ (∫ x, F x ∂μ) = quarters (fun a b => ∫ x, f a b x ∂μ) := by
  rw [funext he]
  have h b : Integrable (fun x => f b false x + f b true x) μ :=
    (hf b false).add (hf b true)
  refine ⟨((h false).add (h true)).smul _,?_⟩
  simp only [quarters]
  rw [integral_smul,integral_add (h false) (h true),
    integral_add (hf false false) (hf false true),integral_add (hf true false) (hf true true)]

namespace Packet

variable [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]
    [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure ρ]
    (P : Packet α μ) (Q : Packet α ρ) (h : P.Separated Q)

private theorem mul_integral (ξ : Probe) :
    P.read ξ * Q.read ξ =
      ∫ z, P.sample ξ z.1 * Q.sample ξ z.2 ∂μ.prod ρ := by
  have hp := P.integrable_sample ξ
  have hq := Q.integrable_sample ξ
  ext t
  rw [ContinuousMap.mul_apply,read,read,ContinuousMap.integral_apply hp,
    ContinuousMap.integral_apply hq,ContinuousMap.integral_apply (hp.mul_prod hq)]
  exact (integral_prod_mul (fun x => P.sample ξ x t) (fun y => Q.sample ξ y t)).symm

theorem product (r : Mesh ν K Δ α) (g : Geometry K Δ) :
    Integrable (P.productAt Q h K Δ) (μ.prod ρ) ∧
    ((∫ z, P.productAt Q h K Δ z ∂μ.prod ρ),fun ξ => P.read ξ * Q.read ξ) ∈ Image K Δ α := by
  obtain ⟨hi,hv⟩ := integral_quarters (fun a b =>
    (P.stack Q h a b).integrable_atPoint r g) (P.productAt_eq Q h K Δ)
  have ha (a b : Bool) := image_mem (P.stack Q h a b) K Δ
  have hm := (Image K Δ α).smul_mem (1/4:ℝ) ((Image K Δ α).add_mem
    ((Image K Δ α).add_mem (ha false false) (ha false true))
    ((Image K Δ α).add_mem (ha true false) (ha true true)))
  refine ⟨hi,?_⟩
  convert hm using 1
  apply Prod.ext
  · exact hv
  funext ξ
  change P.read ξ * Q.read ξ = _
  rw [P.mul_integral Q ξ]
  exact (integral_quarters (fun a b => (P.stack Q h a b).integrable_sample ξ)
    (P.sample_mul Q h ξ)).2

end Packet

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
