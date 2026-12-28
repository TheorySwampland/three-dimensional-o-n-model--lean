module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Touch

/-! Simultaneous comparison of physical legs, including all residual
tables. The comparison only uses jumps of positive rate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
    {q : V → ℝ} {F G : V → Reading V}

theorem compare (hq : 0 ≤ q)
    (hs : ∀ r, 0 ≤ r → r ≤ q → ∀ x,
      F x r - G x r ≤ step R.base F x r - step R.base G x r)
    (x : V) : F x q ≤ G x q := by
  apply Sector.compare R.base (F := fun y => F y) (G := fun y => G y)
    (fun _ => (F _).continuous) (fun _ => (G _).continuous) hq
  intro r hr hr' y
  right
  exact (hs r hr hr' y).trans_eq (by rw [step_eval, step_eval]; rfl)

theorem step_local (x : V) (hq : 0 ≤ q)
    (h : ∀ y, R.base.jump x y ≠ 0 → ∀ u, 0 ≤ u → u ≤ q x →
      F y (Function.update q x u) ≤ G y (Function.update q x u)) :
    step R.base F x q ≤ step R.base G x q := by
  rw [step_eval,step_eval]
  apply Finset.sum_le_sum
  intro y _
  by_cases he : R.base.jump x y = 0
  · simp [he]
  refine mul_le_mul_of_nonneg_left ?_ (R.base.jump_nonneg _ _)
  rw [hold_apply,hold_apply]
  exact intervalIntegral.integral_mono_on (hq x)
    (((F y).continuous.comp (Sector.continuous_section q x)).intervalIntegrable _ _)
    (((G y).continuous.comp (Sector.continuous_section q x)).intervalIntegrable _ _)
    (fun u hu => h y he u hu.1 hu.2)

theorem nonneg_of_step (hq : 0 ≤ q)
    (hs : ∀ r, 0 ≤ r → r ≤ q → ∀ x, step R.base F x r ≤ F x r)
    (x : V) : 0 ≤ F x q := by
  refine compare R (F := 0) hq (fun r hr hr' y => ?_) x
  rw [map_zero]
  exact sub_le_sub_left (hs r hr hr' y) _

theorem green_nonneg (hq : 0 ≤ q) (x y : V) : 0 ≤ Imaginary.green R y x q := by
  refine nonneg_of_step R hq (fun r hr _ z => ?_) x
  rw [Imaginary.green_step R hr]
  apply le_add_of_nonneg_left
  split
  · exact hold_nonneg _ _ hr (fun _ _ _ => (R.Z_pos _).le)
  · exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
