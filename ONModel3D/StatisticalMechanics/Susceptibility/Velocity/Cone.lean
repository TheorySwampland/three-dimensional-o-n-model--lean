module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Box

/-! A periodic one-Lipschitz extension of a coordinate on Q_{3r}. The
center is 9r steps along the selected axis. On the small box that
coordinate realizes the maximum distance to the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad rad_le_iff mem_box_iff natAbs_le_rad)
open Window (radius radius_sub_comm radius_triangle)
open scoped Topology

variable {r : ℕ} {x : Site} {L : Side}

def anchor (r : ℕ) (i : Fin 3) : Site := Pi.single i (9 * (r : ℤ))

def affine (r : ℕ) (i : Fin 3) (x : Site) : ℝ := (x i : ℝ) + 3*r

def cone (r : ℕ) (i : Fin 3) (L : Side) (z : Cube L) : ℝ :=
  max (12 * (r : ℝ) - radius (z - project L (anchor r i))) 0

theorem rad_anchor (i : Fin 3) (hx : x ∈ box (3*r)) :
    (rad (x - anchor r i) : ℤ) = 9 * (r : ℤ) - x i := by
  have hb (j : Fin 3) := (natAbs_le_rad x j).trans (mem_box_iff.mp hx)
  have hi := hb i
  have he : rad (x - anchor r i) = ((x - anchor r i) i).natAbs := by
    refine le_antisymm (rad_le_iff.mpr fun j => ?_) (natAbs_le_rad _ _)
    by_cases hj : j = i
    · subst j
      exact le_rfl
    rw [Pi.sub_apply, Pi.sub_apply, anchor, Pi.single_eq_same, Pi.single_eq_of_ne hj, sub_zero]
    have := hb j
    omega
  rw [he, Pi.sub_apply, anchor, Pi.single_eq_same]
  omega

theorem tendsto_cone (i : Fin 3) (hx : x ∈ box (3*r)) :
    Tendsto (fun L : Side => cone r i L (project L x)) atTop (𝓝 (affine r i x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Kernel.eventually_lift_project (x - anchor r i)] with L hL
  rw [cone, ← map_sub, Kernel.radius_lift, hL]
  have he : (rad (x - anchor r i) : ℝ) = 9 * (r : ℝ) - x i := by
    exact_mod_cast rad_anchor i hx
  have hx' : -(3 * (r : ℝ)) ≤ x i := by
    have h := (natAbs_le_rad x i).trans (mem_box_iff.mp hx)
    exact_mod_cast (show -(3 * (r : ℤ)) ≤ x i by omega)
  rw [affine, he, max_eq_left (by linarith only [hx'])]
  ring

theorem radius_lipschitz (a x y : Cube L) :
    |(radius (x-a) : ℝ) - radius (y-a)| ≤ radius (y-x) := by
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [radius_sub_comm y x]
    exact_mod_cast radius_triangle x y a
  · exact sub_le_iff_le_add.mpr (by exact_mod_cast radius_triangle y x a)

theorem cone_gap (r : ℕ) (i : Fin 3) (x y : Cube L) :
    (cone r i L x - cone r i L y)^2 ≤ (radius (y-x) : ℝ)^2 := by
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact radius_lipschitz _ x y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
end
