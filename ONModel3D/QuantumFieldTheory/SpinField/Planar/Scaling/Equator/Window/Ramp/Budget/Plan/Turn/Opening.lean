module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Interior
import Mathlib.Tactic.Linarith

/-! Both true walls leave a macroscopic open neighborhood around
the current trial cube. On earlier windows and retained white sites
a common, smaller reopening radius suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

namespace Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Tag}

theorem trial_long :
    1024 * radius t.r N (t.height q.i) ≤ t.length q.i := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one (Past.height_nonneg t q.i)).2
    (by norm_num : (0:ℝ) ≤ 1024)).trans (t.magnify le_rfl)

theorem trial_short :
    1024 * t.length q.i ≤ t.outerRadius q.i := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (radius_bound t.resolution.inner t.size.one
    (add_nonneg (Past.height_nonneg t q.i) t.resolution.reserve.le)).2
    (by norm_num : (0:ℝ) ≤ 1024)).trans (t.magnify ?_)
  unfold σ
  linarith only [t.resolution.narrow,t.resolution.reserve]

theorem trial_room {x : Site} (hx : x ∈ q.trial.2.1) :
    move x (box (t.length q.i)) ⊆ q.T := by
  intro y hy
  apply t.inset_cover q.active q.selected
  have hd := Bridge.in_cube.mp (Trial.Relay.offset_subset q.o (t.length q.i) hx)
  exact Bridge.in_cube.mpr ((dist_triangle y x _).trans
    ((add_le_add (Bridge.in_cube.mp hy) hd).trans (by exact_mod_cast
      (show t.length q.i + t.length q.i ≤ t.outerRadius q.i by
        have := q.trial_short
        omega))))

theorem trial_open {x : Site} (hx : x ∈ q.trial.2.1) :
    move x (box (t.length q.i / 16)) ⊆ q.T \ q.Q := by
  intro y hy
  refine mem_sdiff.mpr ⟨q.trial_room hx (Bridge.in_cube.mpr
    ((Bridge.in_cube.mp hy).trans (Nat.cast_le.mpr (Nat.div_le_self _ _)))),?_⟩
  intro he
  have hh := q.trial_long
  have hr := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t q.i)
  let s := t.length q.i / 16 + 2 * radius t.r N (t.height q.i)
  have hd : dist x q.o ≤ (s:ℝ) := by
    rw [show (s:ℝ) = ↑(t.length q.i / 16 : ℕ) + ↑(2 * radius t.r N (t.height q.i) : ℕ)
      by exact Nat.cast_add _ _]
    exact (dist_triangle x y q.o).trans (add_le_add
      ((dist_comm _ _).trans_le (Bridge.in_cube.mp hy))
      (Bridge.in_cube.mp (t.inner_cube q.o q.i he)))
  exact disjoint_left.mp (Trial.Relay.offset_outside
    (show 2 ≤ t.length q.i by omega) (show 4*s < t.length q.i by unfold s; omega))
      hx (Bridge.in_cube.mpr hd)

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
