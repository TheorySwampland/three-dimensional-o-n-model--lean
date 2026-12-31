module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A solenoidal velocity pairs exactly with the corrected
tensor. The diagonal correction cancels at each lattice site
before any discrete integration by parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}

open Rigid.Special.WallFilter.Lattice (pair)
variable {s : Stream i}

private theorem diagonal (F : Frame) (s : Stream i) (n : ℕ) (a : Site) :
    ∑ j, smoothValue F s n j j a = 0 := by
  let x := Stress.position (mesh n) a
  have he : ∑ j, axisDerivative j (Stokes.velocity s.P j) x = 0 := by
    refine Eq.trans ?_ (Stokes.velocity_trace s.P x)
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply,Stress.strain,Matrix.of_apply]
    change _ = (axisDerivative j (Stokes.velocity s.P j) x +
      axisDerivative j (Stokes.velocity s.P j) x)/2
    ring
  simp only [smoothValue,← Finset.mul_sum]
  change volumeWeight F * (_ * ∑ j, axisDerivative j (Stokes.velocity s.P j) x) = _
  rw [he,mul_zero,mul_zero]

private theorem smooth_entry (F : Frame) (s : Stream i) (n : ℕ) (a : Site)
    (hU : ∀ σ, (U σ).IsSymm) (σ : SpinConfiguration 2) :
    ∑ j, ∑ l, smoothValue F s n l j a * Count.corrected (spacing F.t) U F.A l j σ =
      (ratio (spacing F.t) n)⁻¹ * contraction (Linear.strain n s.P a) (U σ) := by
  have hr := Real.exp_pos F.t
  have hc (j : Fin 3) : ∑ l, smoothValue F s n l j a *
      Count.corrected (spacing F.t) U F.A l j σ =
      (∑ l, smoothValue F s n l j a * tensor (spacing F.t) U l j σ) +
        smoothValue F s n j j a * (1/3 * F.A σ) := by
    simp only [Count.corrected,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [ite_eq_left rfl]
      rfl
    intro l _ hl
    rw [ite_eq_right hl,Pi.zero_apply,mul_zero]
  simp only [hc,Finset.sum_add_distrib,← Finset.sum_mul,diagonal,zero_mul,add_zero]
  rw [Finset.sum_comm,Linear.strain,Response.contraction_strain _ _ (hU σ)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,Real.exp_neg]
  rw [smoothValue,volumeWeight,tensor,Pi.smul_apply,smul_eq_mul,hs]
  change ((exp F.t)^3)⁻¹ * (_ * fderiv ℝ (Stokes.velocity s.P j)
    (Stress.position (mesh n) a) (Pi.single l 1)) * _ = _
  field_simp

theorem smooth_contraction (F : Frame) (s : Stream i) (n : ℕ) (hU : ∀ σ, (U σ).IsSymm) :
    (∑ j, ∑ l, pair (3*n) (smoothValue F s n l j)
      (Count.corrected (spacing F.t) U F.A l j)) =
      (ratio (spacing F.t) n)⁻¹ • s.read n U := by
  simp only [pair,Stream.read,Linear.read,Finset.smul_sum]
  simp only [Finset.sum_comm (t := box (3*n))]
  refine Finset.sum_congr rfl fun a _ => ?_
  funext σ
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,QFTInfra.LatticeMaximalCorrelation.shift,
    Function.comp_apply]
  exact smooth_entry F s n a hU _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
