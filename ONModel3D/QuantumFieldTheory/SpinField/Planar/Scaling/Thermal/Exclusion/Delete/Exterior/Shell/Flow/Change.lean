module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Primary
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Change variables on the entire lattice scaling space. The
Jacobian, the corrected speed and the conformal frame together give
the explicit ordered insertion, pointwise even at old centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff
open Stress (Tensor)
open Stress.Fixed (contraction contraction_trace_adjustment)
open Stress.WardFlux.Single (Killing)
open MeasureTheory

variable {x y : Point 2} {ρ t : ℝ} {S : Finset (Point 2)}
    {u : Slots} {G : Slots → ℝ → ℝ} {Q : Point 2 → Tensor}

def stress (Q : Point 2 → Tensor) := ∀ y, (Q y).IsSymm ∧ (Q y).trace = 0

def work (Q : Point 2 → Tensor) (V : Point 2 → Point 2) (y : Point 2) : ℝ :=
  contraction (Q y) (shear V y)

variable (h : Ready ρ t) (hq : stress Q) (hp : Primary G u ρ t Q)
include h hq hp

theorem Ready.entry_eq (x : Point 2) :
    |(fderiv ℝ (total (t*ρ⁻¹)) x).det| •
      work Q (field (Packing.sites u) ρ t) (total (t*ρ⁻¹) x) = integrand G u ρ t x := by
  by_cases hx : x ∈ region (Point 2)
  · have hs := h.scale_pos hx
    rw [(agreement hx ρ t).self_of_nhds,(agreement hx ρ t).fderiv_eq,jacobian hs
      (h.positive x hx).le,smul_eq_mul,work,h.strain_pair (hq _).1 (hq _).2,
      hp.expand hx,h.rotated hx,contraction_smul,mul_assoc]
  rw [work,h.strain_zero (hq _).1 (hq _).2 _ hx,smul_zero,integrand_outside hx]

theorem Ready.change :
    (∫ x, work Q (field (Packing.sites u) ρ t) x) = ∫ x, integrand G u ρ t x := by
  have hf (x : Point 2) (_ : x ∈ Set.univ) :
      HasFDerivWithinAt (total (t*ρ⁻¹)) (fderiv ℝ (total (t*ρ⁻¹)) x) Set.univ x :=
    (h.close.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hf (h.close.bijective.1.injOn)
      (work Q (field (Packing.sites u) ρ t))
  rw [Set.image_univ,Set.range_eq_univ.mpr h.close.bijective.2,
    setIntegral_univ,setIntegral_univ] at he
  exact he.trans (integral_congr_ae (.of_forall (h.entry_eq hq hp)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
