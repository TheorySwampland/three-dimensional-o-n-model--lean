module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radius for reopening an omitted Gaussian site fits at both
walls. Earlier magnetic readings are narrower than this radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i u : ℕ}

def reopen (i : ℕ) :=
  nearRadius t.r N t.α (step t.J) 1024 (t.height i)

def extent (i : ℕ) := radius t.r N (t.height (i+1))

theorem reopen_pos (hr : 1024 * N^t.σ ≤ t.r) (i : ℕ) : 1 ≤ t.reopen i :=
  (t.resolution.near (by norm_num) hr (Past.height_nonneg t i)).1

theorem reopen_bound (i : ℕ) :
    1024 * t.reopen i ≤ radius t.r N (t.height i - t.σ) := by
  have hn := t.size.base
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 1024)).mp (Nat.floor_le (by
    positivity))

theorem reopen_small (i : ℕ) :
    1024 * t.reopen i ≤ radius t.r N (t.height i) :=
  (t.reopen_bound i).trans (radius_mono _ t.size.one (sub_le_self _ t.resolution.reserve.le))

theorem reopen_outer (i : ℕ) :
    1024 * t.reopen i ≤ t.outerRadius i :=
  (t.reopen_bound i).trans (radius_mono _ t.size.one
    (sub_le_sub (le_add_of_nonneg_right t.resolution.width.le) le_rfl))


theorem mesh_extent (i : ℕ) : t.mesh i ≤ t.extent i := by
  apply Nat.le_floor
  rw [Past.height_succ t]
  exact (period_bounds _ t.size.one
    (add_nonneg (Past.height_nonneg t i) t.resolution.width.le)).2

theorem outer_extent (i : ℕ) : t.outerRadius i ≤ t.extent i := by
  apply radius_mono _ t.size.one
  rw [Past.height_succ t]
  exact sub_le_self _ t.resolution.reserve.le

theorem extent_limit (hi : i < t.f) : 8 * t.extent i ≤ t.w := by
  have h := t.size.fits t.large (t.layer_bound _ (t.layer_mem hi)).2
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one (Past.height_nonneg t (i+1))).2
    (by norm_num : (0:ℝ) ≤ 8)) ?_
  rw [Past.height_succ t,mul_left_comm]
  exact h

include t in
theorem large_reserve : 1024 ≤ N^t.σ := by
  have hj : 1 ≤ (t.J:ℝ) := by
    exact_mod_cast t.stop.positive.trans_le t.stop.index
  refine (show (1024 : ℝ) ≤ 16464 * t.J by linarith only [hj]).trans
    (t.clearance.trans (Real.rpow_le_rpow_of_exponent_le t.size.one ?_))
  unfold σ
  linarith only [t.resolution.reserve]


theorem magnify {x y : ℝ} (h : x + t.σ ≤ y) :
    1024 * (t.r * N^x) ≤ t.r * N^y := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right t.large_reserve
    (Real.rpow_nonneg t.size.base.le _)).trans ?_
  rw [mul_comm,← Real.rpow_add t.size.base]
  exact Real.rpow_le_rpow_of_exponent_le t.size.one h

theorem old_short (hu : u < i) : t.length u ≤ t.reopen i := by
  apply Nat.floor_mono
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 1024)]
  apply t.magnify
  have h := Past.height_mono t hu
  rw [Past.height_succ t] at h
  unfold σ
  linarith only [h,t.resolution.reserve,t.resolution.narrow]

theorem extent_short (hs : step t.J ≤ margin t.α / 16384) (i : ℕ) :
    1024 * (t.extent i : ℝ) ≤ t.r * N^(t.height i + separation t.α) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one (Past.height_nonneg t (i+1))).2
    (by norm_num : (0:ℝ) ≤ 1024)) (t.magnify ?_)
  rw [Past.height_succ t]
  unfold separation σ
  linarith only [hs,t.resolution.narrow,t.resolution.width]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
