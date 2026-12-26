module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Transition
import Mathlib.Tactic.Ring

/-! Applying a power to the vacuum multiplies it by the corresponding power of the leading eigenvalue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem act_power (β : ℝ) (m : ℕ) (f : Wave N L) :
    (Charge.op (Vacuum.law N L) (Vacuum.K N L β) ^ (m+1)) f =
      Large.Cylinder.act (Vacuum.law N L) (Spectral.power N L β (m+1)) f := by
  induction m with
  | zero => rw [pow_one]; rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    simp only [Spectral.power, Nat.add_sub_cancel, Large.Cylinder.power_succ,
      Large.Cylinder.act_comp]
    rfl

theorem op_power (β : ℝ) (hm : 0 < m) (f : Wave N L) (x : Layer N L) :
    (Charge.op (Vacuum.law N L) (Vacuum.K N L β) ^ m) f x =
      ∫ y, Spectral.power N L β m (x,y) * f y ∂Vacuum.law N L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [act_power, Large.Cylinder.act_apply]

theorem power_vacuum (N L : ℕ+) (β : ℝ) (m : ℕ) :
    (Charge.op (Vacuum.law N L) (Vacuum.K N L β) ^ m) (vacuum N L β) =
      (Vacuum.lead N L β : ℂ) ^ m • vacuum N L β := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, pow_succ, mul_smul]
    exact congrArg (fun f => (Vacuum.lead N L β : ℂ) ^ m • f)
      (Vacuum.eigen_iff.mp (vacuum_eigen N L β))

theorem power_wave (β : ℝ) (hm : 0 < m) (x : Layer N L) :
    (∫ y, (Spectral.power N L β m (x,y)).re * wave N L β y ∂Vacuum.law N L) =
      Vacuum.lead N L β ^ m * wave N L β x := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, power_real, wave_cast, ← mul_div_assoc,
    integral_div, ← op_power β hm, power_vacuum, ContinuousMap.smul_apply, smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
