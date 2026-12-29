module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Angle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The angular comparison is valid on any finite free region containing
the measured sites. A slot may occur more than once at one lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr)
open Uniqueness.Rank.Radial Angular
open Angular.Lattice (Probe Angle mean scalar gap)
open Angular.Response (domain cost major)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Replica.Matching (charge)

variable {n : ℕ} {D : Set (Point 2)} {α C B Δ : ℝ} {a b : Spacing} {ν π : Bond.State}
    {ξ : Probe}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.ContactGrid (mode continuous_mode)
open Angular.Response (observable)
variable {β : ℝ} {Λ : Finset Site}

private theorem evaluate (x : Fin n → Site) (q : Fin n → Bool) (σ : SpinConfiguration 2) :
    ((charge q x (XY.points Site σ)) : ℂ) = ∏ j, mode (x j) (q j) σ := by
  let e : XY.Charge Site →* ℂ :=
    ⟨⟨fun p => (p (XY.points Site σ) : ℂ),rfl⟩,fun _ _ => rfl⟩
  change e (∏ j, if q j then XY.evaluation (x j) else (XY.evaluation (x j))⁻¹) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases q j
  · exact Circle.coe_inv_eq_conj _
  rfl

private theorem coefficient (ν : Bond.State) (x : Fin n → Site) (q : Fin n → Bool) :
    corr ν (charge q x) = (∫ σ, ∏ j, mode (x j) (q j) σ ∂ν.toMeasure).re := by
  have hc : Continuous (fun σ => ∏ j, mode (x j) (q j) σ) :=
    continuous_finsetProd _ fun _ _ => continuous_mode ..
  refine Eq.trans ?_ (integral_re (hc.integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact congrArg Complex.re (evaluate x q σ)

theorem compares_free (hβ : 0 ≤ β) (hs : ∀ x ∈ D, ξ.site x ∈ Λ) (n : ℕ) :
    Compares (XY.freeLaw β Λ) (XY.freeState β) ξ D n := by
  intro q z hz
  have hh := Removal.phase_le hβ (x := ξ.site ∘ z) (fun i => hs _ (hz i)) q
  simp only [Lattice.Probe.mode,← Lattice.scalar_apply,map_smul,smul_eq_mul]
  rw [Lattice.scalar_apply,Lattice.scalar_apply,Lattice.mean_test,Lattice.mean_test,
    coefficient,coefficient,abs_mul,abs_of_nonneg (ξ.multiplier_positive z)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hh) (ξ.multiplier_positive z)

theorem depends (ξ : Probe) (q : Fin n → Bool) {S : Set Site} {z : Config 2 n}
    (hs : ∀ i, ξ.site (z i) ∈ S) :
    DependsOn (observable (ξ.mode q z)) S := by
  intro σ τ ht
  change ξ.multiplier z * Lattice.test (charge q (ξ.site ∘ z)) (XY.points Site σ) =
    ξ.multiplier z * Lattice.test (charge q (ξ.site ∘ z)) (XY.points Site τ)
  rw [Lattice.test_apply,Lattice.test_apply]
  refine congrArg (ξ.multiplier z * ·) (congrArg Complex.re ?_)
  rw [evaluate,evaluate]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold mode
  simp only [Function.comp_apply,ht _ (hs i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean
end
