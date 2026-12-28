module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Hole

/-! Coupling two transverse lines with the same physical jump rates.
Restoring the field in a hole adds the cost of endpoints in that hole
and charges all other lines by at most the vacuum ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics Susceptibility.Average Transfer
open Imaginary (green green_step)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R S : Rotor V E}
    {A B : Finset V} {q : V → ℝ} {D : ℝ}

theorem green_le (he : R.base = S.base) (hq : 0 ≤ q)
    (hv : ∀ r, 0 ≤ r → r ≤ q → R.Z r ≤ D * S.Z r) (x y : V) :
    green R y x q ≤ D * green S y x q := by
  refine compare R (G := D • green S y) hq (fun r hr hu z => ?_) x
  have hh := hold_mono z hr (F := R.vacuumMap) (G := D • S.vacuumMap)
    (fun u h₁ h₂ => hv u h₁ (h₂.trans hu))
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at hh
  simp only [map_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    green_step R hr, green_step S hr, he]
  split <;> linarith

theorem restore_source (hq : 0 ≤ q)
    (hv : ∀ r, 0 ≤ r → r ≤ q → R.Z r ≤ D * (hole R A).Z r) (x : V) :
    R.M x q ≤ mass R A x q + D * (hole R A).M x q := by
  let S := hole R A
  refine compare R (F := R.sourceMap) (G := mass R A + D • S.sourceMap)
    hq (fun r hr hu z => ?_) x
  have hh := hold_mono z hr (F := R.vacuumMap) (G := D • S.vacuumMap)
    (fun u h₁ h₂ => hv u h₁ (h₂.trans hu))
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at hh
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  change R.M z r - (mass R A z r + D * S.M z r) ≤ _
  rw [mass_step R _ hr, R.single_step hr, S.single_step hr, show S.base = R.base from rfl]
  by_cases hz : z ∈ A
  · rw [ite_eq_left hz, show S.f z = 0 from ite_eq_left hz]
    exact le_of_eq (by ring)
  rw [ite_eq_right hz, show S.f z = R.f z from ite_eq_right hz]
  linarith only [mul_le_mul_of_nonneg_left hh (R.field z)]


theorem mass_nonneg (R : Rotor V E) (A : Finset V) (hq : 0 ≤ q) (x : V) :
    0 ≤ mass R A x q := by
  rw [mass_eq]
  exact Finset.sum_nonneg fun _ _ => endpoint_nonneg R hq _ _

theorem step_mass_le (R : Rotor V E) (A : Finset V) (hq : 0 ≤ q) (x : V) :
    step R.base (mass R A) x q ≤ mass R A x q := by
  rw [mass_step R A hq]
  apply le_add_of_nonneg_left
  split
  · exact mul_nonneg (div_nonneg (R.field _) zero_le_two)
      (hold_nonneg _ _ hq fun _ _ _ => (R.Z_pos _).le)
  · exact le_rfl

theorem restore (hv : ∀ r, 0 ≤ r → r ≤ 1 → R.Z r ≤ D * (hole R A).Z r)
    (B : Finset V) (n : ℕ) (x : V) (hq : 0 ≤ q) (hu : q ≤ 1) :
    touch R B n x q ≤ mass R A x q + D * touch (hole R A) B n x q := by
  induction n generalizing x q with
  | zero =>
    simp only [touch, Pi.zero_apply, ContinuousMap.zero_apply, mul_zero, add_zero]
    exact mass_nonneg R A hq x
  | succ n ih =>
    by_cases hx : x ∈ B
    · rw [touch_in R n hx, touch_in _ n hx]
      exact restore_source hq (fun _ h₁ h₂ => hv _ h₁ (h₂.trans hu)) x
    rw [touch_out R n hx, touch_out _ n hx]
    have hs := step_mono R.base (F := touch R B n)
      (G := mass R A + D • touch (hole R A) B n) hq
      (fun y _ h₁ h₂ => ih y h₁ (h₂.trans hu)) x
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hs
    exact hs.trans (add_le_add (step_mass_le R A hq x) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
