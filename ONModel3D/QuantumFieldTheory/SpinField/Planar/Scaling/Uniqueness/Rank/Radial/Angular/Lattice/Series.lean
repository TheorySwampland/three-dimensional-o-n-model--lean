module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Image

/-! The two quadratic orientations are averaged after integration.
The constant and the two coefficients share one incoming reading. -/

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

theorem mixed_image {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : Bool → X → Copies K Δ) (G : Probe → DoubleAngle) (H : Bool → Probe → DoubleAngle)
    (h : ∀ b, Integrable (f b) μ ∧
      ((∫ x, f b x ∂μ),fun ξ => G ξ * H b ξ) ∈ Image K Δ α)
    {y : X → Copies K Δ} (hy : ∀ x, y x = (1/2:ℝ) • (f true x + f false x)) :
    ((∫ x, y x ∂μ),fun ξ => G ξ * ((1/2:ℝ) • (H true ξ + H false ξ))) ∈ Image K Δ α := by
  have hm := (Image K Δ α).smul_mem (1/2:ℝ) ((Image K Δ α).add_mem (h true).2 (h false).2)
  rw [funext hy,integral_smul,integral_add (h true).1 (h false).1]
  convert hm using 1
  apply Prod.ext
  · rfl
  funext ξ
  change G ξ * ((1/2:ℝ) • (H true ξ + H false ξ)) = _
  rw [mul_smul_comm,mul_add]
  rfl

theorem series_image {a b c : Copies K Δ} (F U V : Probe → DoubleAngle) (t : ℝ)
    (ha : (a,F) ∈ Image K Δ α) (hb : (b,fun ξ => F ξ * U ξ) ∈ Image K Δ α)
    (hc : (c,fun ξ => F ξ * V ξ) ∈ Image K Δ α) :
    (a + (2*t) • b + t^2 • c,
      fun ξ => F ξ * (1 + (2*t) • U ξ + t^2 • V ξ)) ∈ Image K Δ α := by
  let L := Image K Δ α
  have hm := L.add_mem (L.add_mem ha (L.smul_mem (2*t) hb)) (L.smul_mem (t^2) hc)
  convert hm using 1
  apply Prod.ext
  · rfl
  funext ξ
  change F ξ * (1 + (2*t) • U ξ + t^2 • V ξ) = _
  rw [mul_add,mul_add,mul_one,mul_smul_comm,mul_smul_comm]
  rfl

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
