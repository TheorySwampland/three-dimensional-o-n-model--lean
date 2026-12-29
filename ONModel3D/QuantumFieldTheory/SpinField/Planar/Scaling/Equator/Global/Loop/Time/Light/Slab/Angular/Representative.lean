module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Bits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Recovering the spin from one representative per angular cell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open StatisticalMechanics PhaseDiagram
open Equator.Plane (digit coordinate)
open Equator.Plane.Angle (turn step)
open MeasureTheory Filter
open scoped Topology


open Equator.Plane.Angle (bin)
open Real

variable {n : ℕ}

theorem exists_spin (u : Bits n) : ∃ x, read n x = u := by
  have hc : 0 < Fintype.card (Bits n) := Fintype.card_pos
  exact nonempty_of_measureReal_ne_zero (μ := sphereLaw 2) (s := read n ⁻¹' {u})
    (by rw [read_mass]; positivity)

/-- One angle in each dyadic cell. -/
def spin (n : ℕ) (u : Bits n) : Spin 2 := (exists_spin u).choose

@[simp] theorem read_spin (u : Bits n) : read n (spin n u) = u :=
  (exists_spin u).choose_spec

theorem digit_spin (u : Bits n) (i : Fin n) : digit i.val (spin n u) = u i :=
  congrFun (read_spin u) i

theorem same_bin {x y : Spin 2} (h : read n x = read n y) :
    bin n (coordinate x) = bin n (coordinate y) := by
  induction n with
  | zero =>
    simp only [bin,pow_zero,one_mul,Nat.floor_eq_zero.mpr (Equator.Plane.Angle.unit x).2,
      Nat.floor_eq_zero.mpr (Equator.Plane.Angle.unit y).2]
  | succ k ih =>
    have hk : read k x = read k y := funext fun j => congrFun h j.castSucc
    have h₀ := ih hk
    have he : Equator.Plane.Angle.bit k (coordinate x) = Equator.Plane.Angle.bit k (coordinate y) :=
      congrFun h (Fin.last k)
    have h₁ := Equator.Plane.Angle.parent k (coordinate x)
    have h₂ := Equator.Plane.Angle.parent k (coordinate y)
    simp only [Equator.Plane.Angle.bit,decide_eq_decide] at he
    omega

private theorem same_coord {x y : Spin 2} (h : read n x = read n y) :
    coordinate x - coordinate y < (2:ℝ)⁻¹^n := by
  have h₁ : (2:ℝ)^n * coordinate x < (bin n (coordinate x) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : (bin n (coordinate y) : ℝ) ≤ (2:ℝ)^n * coordinate y :=
    Nat.floor_le (mul_nonneg (by positivity) (Equator.Plane.Angle.unit y).1)
  rw [same_bin h] at h₁
  rw [inv_pow, ← one_div, lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n),mul_comm,mul_sub]
  linarith only [h₁,h₂]

theorem coordinate_tendsto (x : Spin 2) :
    Tendsto (fun n => coordinate (spin n (read n x))) atTop (𝓝 (coordinate x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)
  filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq, abs_lt]
  have hy := read_spin (read n x)
  exact ⟨by linarith only [(same_coord hy.symm).trans hn],
    (same_coord hy).trans hn⟩

/-- Taking finer angular records recovers each actual spin,
including the endpoints of all the cells. -/
theorem spin_tendsto (x : Spin 2) :
    Tendsto (fun n => spin n (read n x)) atTop (𝓝 x) := by
  let r (a : ℝ) := XY.point.symm (Circle.exp (π-2*π*a))
  have hc : Continuous r := by
    exact XY.point.symm.continuous.comp (Circle.exp.continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have he (y : Spin 2) : r (coordinate y) = y := by
    dsimp only [r]
    rw [Equator.Plane.Angle.recover, XY.point.symm_apply_apply]
  have hh := (hc.tendsto _).comp (coordinate_tendsto x)
  simpa only [Function.comp_def, he] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
