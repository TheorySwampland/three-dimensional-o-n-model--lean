module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Shear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Regular

/-! Expand the inserted polarization in matrix units. The tensor at
the physical image is evaluated in the frame of the finite conformal
motion, while the extended chart uses the spatially varying time. -/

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

def Primary (G : Slots → ℝ → ℝ) (u : Slots) (ρ t : ℝ) (Q : Point 2 → Tensor) :=
  ∀ x ∈ region (Point 2), x ∉ Packing.sites u → ∀ j : Entry,
    G ((x,j)::u) t = (scale ρ t x)⁻¹ ^ 3 *
      contraction (Q (chart ρ t x))
        (frame ρ t x * Matrix.single j.1 j.2 1 * (frame ρ t x).transpose)

theorem single_pair (T : Tensor) (i j : Fin 3) :
    contraction (Matrix.single i j 1) T = T i j := by
  simp [contraction,Matrix.single_apply,ite_and]

theorem contraction_smul (A B : Tensor) (r : ℝ) :
    contraction A (r • B) = r * contraction A B := by
  simp only [contraction,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..

theorem Primary.expand (hp : Primary G u ρ t Q) (hx : x ∈ region (Point 2)) :
    integrand G u ρ t x = (scale ρ t x)⁻¹ ^ 3 *
      contraction (Q (chart ρ t x)) (frame ρ t x *
        vecMulVec (velocity ρ x) (carried (Packing.sites u) ρ t x) *
          (frame ρ t x).transpose) := by
  by_cases hn : x ∈ Packing.sites u
  · have he : ¬ Packing.Admits fraction (Packing.sites u) x :=
      fun h => h.new fraction_pos hn
    have hz : carried (Packing.sites u) ρ t x = 0 := by
      funext j
      rw [carried,Shell.normal,cutoff_zero he,minor_zero,Pi.zero_apply]
    rw [integrand_zero he,hz]
    simp [contraction]
  rw [contraction_transform,integrand,Fintype.sum_prod_type,contraction,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp x hx hn,contraction_transform,single_pair,kernel,vecMulVec_apply,carried]
  exact mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
