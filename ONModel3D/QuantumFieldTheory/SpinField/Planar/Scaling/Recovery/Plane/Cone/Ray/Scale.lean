module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Filter
open Scaling.Equator.Loop.Time
open scoped Topology

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ} {s : ℝ}

private theorem horizon_limit (ht : Tendsto t U atTop) (hs : 0 < s) :
    Tendsto (fun n => Real.exp (t n) / 2 * s) U atTop :=
  ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two).atTop_mul_const hs

/-- A positive physical heat time entails a divergent number of lattice steps. -/
theorem count_limit (ht : Tendsto t U atTop) (hs : 0 < s) :
    Tendsto (Light.Plane.count t s) U atTop :=
  tendsto_nat_floor_atTop.comp (horizon_limit ht hs)

/-- A sufficiently far lattice displacement exceeds any prescribed fixed
multiple of the inverse spacing. -/
theorem reaches (ht : Tendsto t U atTop) (hs : 0 < s) (C : ℝ) :
    ∃ N : ℕ, ∀ p : ℕ → ℕ, Far U (Light.Plane.count t s) N p →
      ∀ᶠ n in U, C * Real.exp (t n) ≤ (p n : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (4 * (2097152 * C) / s)
  have hcoef : 2097152 * C ≤ (N : ℝ) * s / 4 := by
    have h := (div_le_iff₀ hs).mp hN
    linarith only [h]
  refine ⟨N,fun p hp => ?_⟩
  filter_upwards [hp,(horizon_limit ht hs).eventually_ge_atTop 2] with n hfar hlarge
  have hf : Real.exp (t n) / 2 * s < (Light.Plane.count t s n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb : Real.exp (t n) * s / 4 ≤ (Light.Plane.count t s n : ℝ) := by
    linarith only [hf,hlarge]
  have h₁ := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (t n)).le
  have h₂ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  have h₃ : (N : ℝ) * (Light.Plane.count t s n : ℝ) ≤ 2097152 * (p n : ℝ) := by
    exact_mod_cast hfar
  linarith only [h₁,h₂,h₃]

/-- For each number of strides there is a far displacement of bounded
size in physical coordinates. -/
theorem far_constant (ht : Tendsto t U atTop) (hs : 0 < s) (N : ℕ) :
    ∃ p, Far U (Light.Plane.count t s) N p ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in U, (p n : ℝ) ≤ C * Real.exp (t n) := by
  let p (n : ℕ) := N * Light.Plane.count t s n
  let C := (N : ℝ) * s / 2 + 1
  refine ⟨p,Eventually.of_forall fun n => ?_,C,by dsimp [C]; positivity,?_⟩
  · change p n ≤ 2097152 * p n
    simpa only [one_mul] using (Nat.mul_le_mul_right (p n) (by decide : 1 ≤ 2097152))
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop 0] with n hn
  change 0 ≤ Real.exp (t n) at hn
  have hf : (Light.Plane.count t s n : ℝ) ≤ Real.exp (t n) / 2 * s :=
    Nat.floor_le (mul_nonneg (div_nonneg hn zero_le_two) hs.le)
  have hb := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  simp only [p,Nat.cast_mul,C]
  linarith only [hb,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
