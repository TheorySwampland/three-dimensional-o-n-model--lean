module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Generator
import Mathlib.Tactic.Positivity

/-! A continuous majorant for the matrix of the shell equation.
The argument of this majorant is the rescaled displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open QFTInfra.Foundation QFTInfra.CFT
open WardFlux (jac)
open WardFlux.Single (Killing)
open Tier.Ward (Velocity)
open Tower.Charge (skew variation)
open scoped ContDiff

def size (b x : Point 2) :=
  ‖rate b x‖ + ∑ s, ∑ i, ∑ j, ‖coefficient b x s i j‖

theorem size_nonneg (b x : Point 2) : 0 ≤ size b x := by
  unfold size
  positivity

theorem effect_bound (b x : Point 2) (Y : Components) :
    ‖effect b x Y‖ ≤ size b x * ‖Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (size_nonneg ..) (norm_nonneg _))).mpr ?_
  intro s
  unfold effect size
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm Y s) (norm_nonneg _)
  have hl := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => ∑ i, ∑ j, ‖coefficient b x a i j‖)
    (fun _ _ => by positivity) (Finset.mem_univ s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (norm_nonneg Y))
  simp only [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm Y (i,j)) (norm_nonneg _)

theorem jac_drift_continuous (i j : Fin 3) :
    Continuous (fun p : Point 2 × Point 2 => jac (drift p.1) p.2 i j) := by
  simp only [jac_drift]
  refine continuous_finsetSum _ fun a _ => ?_
  exact ((continuous_apply a).comp continuous_fst).mul
    ((Killing.smooth_slot (Velocity.K a).smooth i j).continuous.comp continuous_snd)

theorem coefficient_continuous (s : Fin 3 × Fin 3) (i j : Fin 3) :
    Continuous (fun p : Point 2 × Point 2 => coefficient p.1 p.2 s i j) := by
  have h (a c : Fin 3) : Continuous (fun p : Point 2 × Point 2 => skew (drift p.1) p.2 a c) :=
    ((jac_drift_continuous a c).sub (jac_drift_continuous c a)).div_const _
  simp only [coefficient,variation,Matrix.sub_apply,Matrix.mul_apply]
  exact ((continuous_finsetSum _ fun k _ => (h i k).mul continuous_const).sub
    (continuous_finsetSum _ fun k _ => continuous_const.mul (h k j))).div_const _

theorem size_continuous : Continuous (fun p : Point 2 × Point 2 => size p.1 p.2) :=
  (continuous_finsetSum _ fun i _ => jac_drift_continuous i i).norm.add
    (continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (coefficient_continuous s i j).norm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
