module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Ghost

/-! At a source of maximal phase, the difference of two directed legs
has a nonnegative stopping coefficient. The comparison of partition
ratios therefore survives every possible holding interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open StatisticalMechanics NonGaussian.Bridge
open Susceptibility.Average Transfer

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E) (ψ : V → ℝ) (a : ℝ)

def signal : V → Reading V :=
  Real.exp a • leg R (-ψ) - Real.exp (-a) • leg R ψ

def bound : V → Reading V :=
  ∑ y, (R.f y * Real.sinh (a - ψ y)) • green R y

theorem bound_eq (x : V) :
    bound R ψ a x 1 = R.Z 1 * (2 * ∑ y, R.f y * K R x y * Real.sinh (a - ψ y)) := by
  simp only [bound,Finset.sum_apply,Pi.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,green_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq V]

theorem signal_step {q : V → ℝ} (hq : 0 ≤ q) (x : V) :
    signal R ψ a x q = R.f x * Real.sinh (a - ψ x) * hold x (Z R ψ) q +
      step R.base (signal R ψ a) x q := by
  simp only [signal,map_sub,map_smul,Pi.smul_apply,Pi.sub_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,leg_step R _ _ hq,Z_neg,Pi.neg_apply]
  rw [Real.sinh_eq,sub_eq_add_neg a (ψ x),neg_add,neg_neg,Real.exp_add,Real.exp_add]
  ring

theorem bound_step {q : V → ℝ} (hq : 0 ≤ q) (x : V) :
    bound R ψ a x q = R.f x * Real.sinh (a - ψ x) * hold x R.vacuumMap q +
      step R.base (bound R ψ a) x q := by
  simp only [bound,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,green_step R hq,mul_add,Finset.sum_add_distrib,
    mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem signal_le (ha : ∀ y, ψ y ≤ a) (x : V) :
    signal R ψ a x 1 / Z R ψ 1 ≤
      2 * ∑ y, R.f y * K R x y * Real.sinh (a - ψ y) := by
  let G := R.Z 1 • signal R ψ a - Z R ψ 1 • bound R ψ a
  have h : G x 1 ≤ 0 := by
    refine Sector.subsolution_nonpos R.base (F := fun y => G y)
      (fun y => (G y).continuous) zero_le_one ?_ x
    intro q hq hq' z
    right
    change G z q ≤ ∑ j, R.base.jump z j * hold z (G j) q
    rw [← step_eval]
    have hh : hold z (R.Z 1 • Z R ψ) q ≤ hold z (Z R ψ 1 • R.vacuumMap) q := by
      refine hold_mono z hq fun r _ hr => ?_
      change R.Z 1 * Z R ψ r ≤ Z R ψ 1 * R.Z r
      rw [mul_comm,mul_comm (Z R ψ 1)]
      exact (div_le_div_iff₀ (Z_pos R ψ 1) (R.Z_pos 1)).mp
        (Z_weaken R ψ (hr.trans hq'))
    simp only [map_smul, ContinuousMap.smul_apply,smul_eq_mul] at hh
    have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (R.field z)
      (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr (ha z))))
    simp only [G,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,smul_eq_mul,signal_step R ψ a hq,bound_step R ψ a hq]
    linarith only [ht]
  simp only [G,Pi.sub_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,bound_eq] at h
  rw [div_le_iff₀ (Z_pos _ _ _)]
  exact le_of_mul_le_mul_left (by linarith only [h]) (R.Z_pos 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
end
