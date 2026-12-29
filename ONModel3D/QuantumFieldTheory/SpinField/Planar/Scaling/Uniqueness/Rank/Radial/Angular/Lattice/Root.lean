module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Orbit

/-! Both types of initial vector have a common sign on the free lattice.
Consequently every pair of insertion orbits has nonnegative inner product. -/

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

variable (r : Mesh ν K Δ α) (g : Geometry K Δ) {a : Sheet} (R : Initial.Region a)
    {κ : Location → ℝ} (hκ : Continuous κ)

include r g in
theorem first :
    (Initial.first K Δ R κ,fun ξ => base Δ a ξ *
      ((Zone.ofRegion R).one α ((Zone.ofRegion R).plane_continuous α Δ hκ)).read ξ)
      ∈ Image K Δ α := by
  let Z := Zone.ofRegion R
  let P := Z.one α (Z.plane_continuous α Δ hκ)
  have h := (P.unscaled_image a (Zone.pair_apart R α) (Zone.pair_apart R α) r g).2
  have he : (∫ z, P.unscaled a K Δ z ∂Z.single) = Initial.first K Δ R κ := by
    unfold P
    simp_rw [Z.one_unscaled K α Δ hκ]
    exact Z.first (fun z => κ z • Initial.linear K Δ a z)
  rw [he] at h
  exact h

include g in
theorem second :
    let Z := Zone.ofRegion R
    let P := Z.twin r.lower r.upper (Z.plane_continuous α Δ hκ)
    (Initial.second K Δ R κ,fun ξ => base Δ a ξ *
      ((1/2:ℝ) • ((P true).read ξ + (P false).read ξ))) ∈ Image K Δ α := by
  intro Z P
  have he : Initial.second K Δ R κ =
      ∫ u, (κ u.val.1 * κ u.val.2) • Initial.quadratic K Δ a u.val ∂Z.double :=
    (Z.second (fun u => (κ u.1 * κ u.2) • Initial.quadratic K Δ a u)).symm
  rw [he]
  refine mixed_image (fun b => (P b).unscaled a K Δ) (base Δ a) (fun b => (P b).read)
    (fun b => ?_) (Z.twin_mix K r.lower r.upper Δ hκ a)
  exact (P b).unscaled_image a (Zone.quad_apart R α b) (Zone.quad_apart R α (!b)) r g

include r g hκ in
theorem start (t : ℝ) : Certified α (Initial.start K Δ R κ t) := by
  let Z := Zone.ofRegion R
  let hw := Z.plane_continuous α Δ hκ
  let P := Z.one α hw
  let U := Z.twin r.lower r.upper hw
  refine ⟨fun ξ => base Δ a ξ * Z.multiplier r.lower r.upper hw t ξ,?_,?_⟩
  · exact series_image (base Δ a) P.read
      (fun ξ => (1/2:ℝ) • ((U true).read ξ + (U false).read ξ)) t
      (basic_mem K Δ α a) (first r g R hκ) (second r g R hκ)
  intro ξ
  rw [← neg_mul]
  exact (square_base Δ a ξ).mul (Z.square_multiplier r.lower r.upper hw t ξ)

include r g in
theorem root (v : Copies K Δ) (hv : Initial.Root K Δ v) : Certified α v := by
  cases hv with
  | basic b _ => exact ⟨_,basic_mem K Δ α b,square_base Δ b⟩
  | start _ S _ h _ t => exact start r g S h t

include r in
theorem paired (p : Profile K Δ) (hu : Δ ≤ 3/4) : Paired p hu :=
  orbit r p hu (root r p.geometry)

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
