module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Charge
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Divergence

/-! Complete each physical charge at the field vertex and evaluate it
with the field radius fixed at one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open NonGaussian.Bridge Sector
open Rotor (extend extend_nonneg extend_one extend_mono continuous_extend)
open Transfer (Reading)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

def complete (A : V → ℤ) : Option V → ℤ
  | none => -∑ x, A x
  | some x => A x

def unnormalized (A : V → ℤ) : Reading V :=
  ⟨fun q => value R.graph (complete A) (extend q), (continuous_value _ _).comp continuous_extend⟩

omit [Fintype V] in
private theorem prod_charge (A : V → ℤ) (z : Circle) (s : Finset V) :
    ∏ x ∈ s, z ^ A x = z ^ ∑ x ∈ s, A x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,zpow_zero]
  | insert x s hx ih => rw [Finset.prod_insert hx,Finset.sum_insert hx,ih,zpow_add]

theorem relative_mark (A : V → ℤ) (z : Option V → Circle) :
    mark (complete A) z = mark A (Rotor.relative V z) := by
  change XY.Current.integerCharge (complete A) z = XY.Current.integerCharge A (Rotor.relative V z)
  rw [XY.Current.integerCharge_apply,XY.Current.integerCharge_apply,Fintype.prod_option]
  change z none ^ (-∑ x, A x) * (∏ x, z (some x) ^ A x) =
    ∏ x, (z (some x) / z none) ^ A x
  simp only [div_zpow,Finset.prod_div_distrib,prod_charge,zpow_neg]
  rw [div_eq_mul_inv,mul_comm]

theorem unnormalized_eq (A : V → ℤ) (q : V → ℝ) :
    unnormalized R A q = R.Z q * (R.weaken q).read (mark A) := by
  rw [← R.fourier_relative q _ _ (relative_mark A),XY.fourier]
  exact (mul_div_cancel₀ _ (R.Z_pos q).ne').symm

theorem unnormalized_one (A : V → ℤ) :
    unnormalized R A 1 = R.Z 1 * R.read (mark A) := by
  rw [unnormalized_eq,Rotor.weaken_one]

theorem unnormalized_nonneg (A : V → ℤ) (q : V → ℝ) : 0 ≤ unnormalized R A q :=
  value_nonneg _ _ _

theorem unnormalized_le (A : V → ℤ) {q : V → ℝ} (hq : q ≤ 1) :
    unnormalized R A q ≤ R.Z 1 :=
  (value_le _ _ _).trans (vacuum_mono R.graph (extend_mono hq))

variable [DecidableEq V]

theorem complete_add (A : V → ℤ) (x : V) :
    complete (A + unit x) = complete A + unit (some x) - unit none := by
  funext y
  cases y with
  | none => simp [complete,unit,Finset.sum_add_distrib,Finset.sum_pi_single']; omega
  | some y => simp [complete,unit,Pi.single_apply]

theorem complete_sub (A : V → ℤ) (x : V) :
    complete (A - unit x) = complete A - unit (some x) + unit none := by
  funext y
  cases y with
  | none => simp [complete,unit,Finset.sum_sub_distrib,Finset.sum_pi_single']; omega
  | some y => simp [complete,unit,Pi.single_apply]

theorem complete_shift (A : V → ℤ) (x y : V) :
    complete (A + unit x - unit y) = complete A + unit (some x) - unit (some y) := by
  rw [complete_sub,complete_add]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
