module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Change
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate the inverse in the norm transported from the physical
space. The two changes of norm are paid once for the entire power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Change

open Filter Real
open scoped Classical Topology Ring

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {C d : ℝ}
    {D S : F ≃ₗ[ℝ] F} {P : F ≃ₗ[ℝ] G}
    {ι : Type} {l : Filter ι} {M : ι → F →L[ℝ] F}

structure Chart (P : F ≃ₗ[ℝ] G) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  forward : ∀ z, ‖P z‖ ≤ C*‖z‖
  backward : ∀ y, ‖P.symm y‖ ≤ C*‖y‖

def Rate (P : F ≃ₗ[ℝ] G) (S : F ≃ₗ[ℝ] F) (d : ℝ) : Prop :=
  ∀ z, ‖P (S.symm z)‖ ≤ exp d * ‖P z‖

theorem Chart.bound (h : Chart P C) (z : F) : ‖z‖ ≤ C*‖P z‖ := by
  have hu := h.backward (P z)
  rwa [P.symm_apply_apply] at hu

theorem Rate.iterate (h : Rate P S d) (n : ℕ) (z : F) :
    ‖P ((S⁻¹^n) z)‖ ≤ exp (d*n) * ‖P z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,mul_add,mul_one,Real.exp_add,
      mul_comm (exp (d*(n:ℝ))),mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos d).le)

theorem Chart.iterate (h : Chart P C) (hs : Rate P S d) (n : ℕ) (z : F) :
    ‖(S⁻¹^n) z‖ ≤ C^2*exp (d*n)*‖z‖ := by
  refine (h.bound _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hs.iterate n z).trans
    (mul_le_mul_of_nonneg_left (h.forward z) (Real.exp_pos _).le)) h.nonneg).trans_eq ?_
  ring

variable [FiniteDimensional ℝ F]

theorem Chart.perturb (h : Chart P C) (hs : Rate P D 0)
    {T : F →L[ℝ] F} (ht : IsUnit T)
    (he : C*‖T⁻¹ʳ - linear D.symm‖*C + 1 ≤ exp d) :
    Rate P (action T) d := by
  intro z
  have h₀ : ‖P (D.symm z)‖ ≤ ‖P z‖ := by simpa only [Real.exp_zero,one_mul] using hs z
  have h₁ : ‖P ((action T).symm z) - P (D.symm z)‖ ≤
      C*‖T⁻¹ʳ - linear D.symm‖*C*‖P z‖ := by
    rw [inverse_eq ht,← map_sub]
    have hu : ‖T⁻¹ʳ z-D.symm z‖ ≤ ‖T⁻¹ʳ - linear D.symm‖ * ‖z‖ :=
      (T⁻¹ʳ - linear D.symm).le_opNorm z
    refine (h.forward _).trans ((mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left (h.bound z) (norm_nonneg _))) h.nonneg).trans_eq ?_)
    ring
  refine (norm_le_norm_sub_add _ (P (D.symm z))).trans ((add_le_add h₁ h₀).trans ?_)
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg (P z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Change
end
