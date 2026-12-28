module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Compare

/-! The endpoint law of the transverse line, before division by the
partition function. The identity with the magnetic reading holds on
every residual graph and includes a stop at the initial site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics Susceptibility.Average Transfer
open Imaginary (green green_step green_eq K)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
    {q : V → ℝ}

def endpoint (x y : V) (q : V → ℝ) : ℝ := R.f y / 2 * green R y x q

def mass (B : Finset V) : V → Reading V :=
  ∑ y ∈ B, (R.f y / 2) • green R y

omit [DecidableEq V] in
theorem mass_eq (B : Finset V) (x : V) (q : V → ℝ) :
    mass R B x q = ∑ y ∈ B, endpoint R x y q := by
  simp only [mass, Finset.sum_apply, ContinuousMap.sum_apply, Pi.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, endpoint]

theorem endpoint_nonneg (hq : 0 ≤ q) (x y : V) : 0 ≤ endpoint R x y q :=
  mul_nonneg (div_nonneg (R.field _) zero_le_two) (green_nonneg R hq x y)

omit [DecidableEq V] in
theorem endpoint_one (x y : V) : endpoint R x y 1 = R.Z 1 * (R.f y * K R x y) := by
  rw [endpoint, green_eq]
  ring

theorem mass_step (B : Finset V) (hq : 0 ≤ q) (x : V) :
    mass R B x q = (if x ∈ B then R.f x / 2 * hold x R.vacuumMap q else 0) +
      step R.base (mass R B) x q := by
  simp only [mass, map_sum, map_smul, Finset.sum_apply, ContinuousMap.sum_apply,
    Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, green_step R hq,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq]

theorem mass_le (B : Finset V) (hq : 0 ≤ q) (x : V) :
    mass R B x q ≤ R.M x q := by
  refine compare R (G := R.sourceMap) hq (fun r hr _ y => ?_) x
  change mass R B y r - R.M y r ≤ _
  rw [mass_step R B hr, R.single_step hr]
  have h : 0 ≤ R.f y / 2 * hold y R.vacuumMap r :=
    mul_nonneg (div_nonneg (R.field _) zero_le_two)
      (hold_nonneg _ _ hr fun _ _ _ => (R.Z_pos _).le)
  split <;> linarith

theorem total (hq : 0 ≤ q) (x : V) : ∑ y, endpoint R x y q = R.M x q := by
  rw [← mass_eq]
  refine (mass_le R _ hq x).antisymm ?_
  refine compare R (F := R.sourceMap) hq (fun r hr _ y => ?_) x
  change R.M y r - mass R Finset.univ y r ≤ _
  rw [mass_step R _ hr, R.single_step hr, ite_eq_left (Finset.mem_univ _)]
  exact (add_sub_add_left_eq_sub _ _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
