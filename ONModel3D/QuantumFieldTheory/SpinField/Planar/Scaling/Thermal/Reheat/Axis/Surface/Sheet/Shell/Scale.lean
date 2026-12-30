module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Result
import Mathlib.Tactic.Linarith

/-! Choose a local radius in the mass window, with radius one
allowed at any temperature. The number of grid cells is at most a
constant times the cube of the separation in mass units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Sheet (Covered Graph cube_mono window)
open Equator.Window.Bridge (in_cube)
open Equator.Window.Ramp (neighbor_ball)
open UniqueCFT.Entropy (cmi cmi_symm cmi_chain Submodular)
open Stress.Fixed.Construction.Displacement.Report

variable {R r n t k l : ℕ} {o c d : Site} {A B J P T U V : Finset Site}

structure Scale (β : ℝ) (R n r q : ℕ) : Prop where
  large : 100 ≤ R
  start : 1 ≤ r
  small : 100*r ≤ R
  lower : 2*r ≤ n
  upper : 4*n ≤ R
  mass : (r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1
  grid : 3*R < q*r
  count : 2*(q:ℝ)+1 ≤ 2000 * (1 + n * Thermal.m β)

theorem scale (β : ℝ) (hβ : 0 ≤ Thermal.m β) (hR : 100 ≤ R) :
    ∃ n r q, Scale β R n r q := by
  let n := R/4
  let w := 1 + n * Thermal.m β
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hn : 4*n ≤ R := by unfold n; omega
  have h₁ : (R:ℝ) ≤ 5*n := by exact_mod_cast (show R ≤ 5*n by unfold n; omega)
  let v := R / (100*w)
  let r := max 1 ⌊v⌋₊
  have hr : 1 ≤ r := le_max_left ..
  have hr' : 100*r ≤ R := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    rcases max_choice 1 ⌊v⌋₊ with he | he
    · rw [show r = 1 from he,Nat.cast_one,mul_one]
      exact_mod_cast hR
    rw [show r = ⌊v⌋₊ from he]
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by unfold v; positivity))
      (by norm_num : (0:ℝ) ≤ 100)).trans ?_
    rw [show v = R / (100*w) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) R)]
  have hm : (r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1 := by
    rcases max_choice 1 ⌊v⌋₊ with he | he
    · exact Or.inr he
    left
    rw [show r = ⌊v⌋₊ from he]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by unfold v; positivity)) hβ).trans ?_
    rw [show v = R / (100*w) from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold w
    linarith only [mul_le_mul_of_nonneg_right h₁ hβ,
      show 0 ≤ (n:ℝ) * Thermal.m β by positivity]
  have hx : v ≤ 2*(r:ℝ) := by
    have h₂ : (⌊v⌋₊:ℝ) ≤ r := Nat.cast_le.mpr (le_max_right ..)
    have h₃ : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
    linarith only [h₂,h₃,Nat.lt_floor_add_one v]
  have h₄ : (R:ℝ) ≤ 2*r*(100*w) := (div_le_iff₀ (by positivity : 0 < 100*w)).mp hx
  let q := ⌈4*(R:ℝ)/r⌉₊
  have hq : 4*(R:ℝ) ≤ q*r := (div_le_iff₀ (by positivity : 0 < (r:ℝ))).mp (Nat.le_ceil _)
  have hq' : 4*R ≤ q*r := by exact_mod_cast hq
  refine ⟨n,r,q,hR,hr,hr',by unfold n; omega,hn,hm,by omega,?_⟩
  have hu : (q:ℝ) ≤ 800*w + 1 := by
    refine (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4*(R:ℝ)/r)).le.trans
      (add_le_add ?_ le_rfl)
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₄]
  change 2*(q:ℝ)+1 ≤ 2000*w
  linarith only [hu,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end
