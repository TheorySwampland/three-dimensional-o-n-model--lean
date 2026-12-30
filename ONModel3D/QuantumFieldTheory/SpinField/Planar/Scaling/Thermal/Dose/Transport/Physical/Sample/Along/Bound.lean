module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Spread
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split the available transfer distance between the horizontal
differences. Each consumes only its allotted share of heat. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light.Plane (Whole forward forward_norm)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {a d b : ℝ} {n m : ℕ}

private theorem factorial (hd : 0 < d) (n : ℕ) :
    ((131072/d)*n)^n ≤ (1000000/d)^n * n.factorial := by
  have h : (n:ℝ)^n / n.factorial ≤ 3^n := calc
    _ ≤ Real.exp (n:ℝ) := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) n
    _ = (Real.exp 1)^n := by rw [← Real.exp_natCast_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp h)
    (by positivity : 0 ≤ ((131072:ℝ)/d)^n)).trans ?_
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  norm_num

theorem op_bound (j : Fin 2) (ha : 0 < a) (hd : 0 < d) (hg : d ≤ a*m)
    (hm : 16*n ≤ m) :
    a⁻¹^n * ‖(1 - Planar.Recovery.Plane.Cone.U hν j ^ 2)^n * (forward hν)^m‖ ≤
      (1000000/d)^n * n.factorial := by
  have hs := Planar.Recovery.Plane.Cone.spread_power (Planar.Recovery.Plane.Cone.U_sq_norm hν j) (forward_norm hν)
    ((Planar.Recovery.Plane.Cone.forward_commute hν j).symm.pow_left 2) 1
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa using hs 0 0 m (by simp)
  let L := m / (16*n)
  have hp : 0 < 16*n := Nat.mul_pos (by decide) hn
  have hl : 0 < L := Nat.div_pos hm hp
  have ht : (2*(8*L))*n ≤ m := calc
    _ = L*(16*n) := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _
  have hw := hs _ _ _ ht
  rw [pow_one,Nat.cast_one,one_mul] at hw
  have hw' := hw.trans (pow_le_pow_left₀ (norm_nonneg _) (Planar.Recovery.Plane.Cone.bound hν j L hl) n)
  refine (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ a⁻¹^n)).trans ?_
  rw [← mul_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ n) (factorial hd n)
  have hu : (m:ℝ) ≤ 16*n*((L:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ m hp).le
  have hu' := hg.trans (mul_le_mul_of_nonneg_left hu ha.le)
  field_simp
  linarith only [hu']

noncomputable def move (j : Fin 2) (k : ℤ) : Whole ν →L[ℂ] Whole ν :=
  Planar.Recovery.Plane.Cone.spatial hν (Pi.single j.succ (2*k)) (Planar.Recovery.Plane.Cone.transverse_plane j (2*k))

theorem move_next (j : Fin 2) (k : ℤ) :
    move hν j (k+1) = move hν j k * (Planar.Recovery.Plane.Cone.U hν j ^ 2) := by
  rw [move,move,Planar.Recovery.Plane.Cone.U_sq,Planar.Recovery.Plane.Cone.spatial_add]
  congr 1
  rw [mul_add,mul_one,Pi.single_add]

noncomputable def read (j : Fin 2) (a : ℝ) (m : ℕ) (x y : Whole ν) (n : ℕ) (k : ℤ) : ℝ :=
  (-a⁻¹)^n * (⟪x,move hν j k (((1 - Planar.Recovery.Plane.Cone.U hν j ^ 2)^n * (forward hν)^m : Whole ν →L[ℂ] Whole ν) y)⟫_ℂ).re

theorem read_zero (j : Fin 2) (a : ℝ) (m : ℕ) (x y : Whole ν) (k : ℤ) :
    read hν j a m x y 0 k = (⟪x,move hν j k (((forward hν)^m) y)⟫_ℂ).re := by
  rw [read,pow_zero,pow_zero,one_mul,one_mul]

theorem read_step (j : Fin 2) (ha : 0 < a) (m : ℕ) (x y : Whole ν) (n : ℕ) (k : ℤ) :
    read hν j a m x y n (k+1) - read hν j a m x y n k =
      a * read hν j a m x y (n+1) k := by
  rw [read,read,read,move_next,pow_succ' (1 - Planar.Recovery.Plane.Cone.U hν j ^ 2),mul_assoc]
  simp only [sub_apply,mul_apply_eq_comp,one_apply_eq_self,map_sub,
    inner_sub_right,Complex.sub_re]
  rw [pow_succ (-a⁻¹)]
  field_simp
  ring

theorem read_bound (j : Fin 2) (ha : 0 < a) (hd : 0 < d) (hg : d ≤ a*m)
    (hm : 16*n ≤ m) {x y : Whole ν} (hb : ‖x‖ * ‖y‖ ≤ b) (k : ℤ) :
    |read hν j a m x y n k| ≤ b * (1000000/d)^n * n.factorial := by
  let A := (1 - Planar.Recovery.Plane.Cone.U hν j ^ 2)^n * (forward hν)^m
  have h₀ : |(⟪x,move hν j k (A y)⟫_ℂ).re| ≤ ‖x‖ * (‖A‖ * ‖y‖) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
    rw [move,Planar.Recovery.Plane.Cone.spatial_norm]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)
  rw [read,abs_mul,abs_pow,abs_neg,abs_of_pos (inv_pos.mpr ha)]
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ a⁻¹^n)).trans ?_
  rw [show a⁻¹^n * (‖x‖ * (‖A‖ * ‖y‖)) = (‖x‖ * ‖y‖) * (a⁻¹^n * ‖A‖) by ring,
    mul_assoc b]
  exact mul_le_mul hb (op_bound hν j ha hd hg hm) (by positivity)
    ((by positivity : 0 ≤ ‖x‖ * ‖y‖).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
