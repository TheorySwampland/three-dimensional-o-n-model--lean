module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Reflection across the first coordinate hyperplane acts
without fixed cells at every resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


def flip (z : Space) : Space := toLp 2 fun i => if i = 0 then -z i else z i

def half : Set Space := {z | 0 < z 0}

theorem flip_twice (z : Space) : flip (flip z) = z := by
  ext i
  by_cases hi : i = 0 <;> simp [flip,hi]

theorem flip_norm (z : Space) : ‖flip z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq,norm_sq z]
  simp [flip]

theorem flip_dist (z w : Space) : dist (flip z) (flip w) = dist z w := by
  have he : flip (z-w) = flip z - flip w := by
    ext i
    simp only [flip,PiLp.sub_apply,ofLp_toLp]
    split <;> ring
  rw [dist_eq_norm,← he,flip_norm,dist_eq_norm]

theorem flip_smul (r : ℝ) (z : Space) : flip (r • z) = r • flip z := by
  ext i
  simp [flip,mul_ite]

theorem flip_continuous : Continuous flip := Isometry.continuous (Isometry.of_dist_eq flip_dist)

theorem half_open : IsOpen half :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)

namespace Cell

variable {n : ℕ}

def mirror (u : Cell n) : Cell n :=
  (u.1,if u.1 = 0 then !u.2.1 else u.2.1,
    fun j => if u.1.succAbove j = 0 then (u.2.2 j).rev else u.2.2 j)

theorem mirror_mirror (u : Cell n) : mirror (mirror u) = u := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · by_cases h : u.1 = 0 <;> simp [mirror,h]
  funext j
  by_cases h : u.1.succAbove j = 0 <;> simp [mirror,h]

theorem pivot_mirror (u : Cell n) : (mirror u).pivot = flip u.pivot := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove u.1 i with h|⟨j,h⟩
  · subst i
    change pivot (mirror u) (mirror u).1 =
      if u.1 = 0 then -pivot u u.1 else pivot u u.1
    rw [fixed,fixed]
    by_cases he : u.1 = 0 <;> cases hb : u.2.1 <;> simp [mirror,he,hb]
  · subst i
    change pivot (mirror u) ((mirror u).1.succAbove j) =
      if u.1.succAbove j = 0 then -pivot u (u.1.succAbove j) else pivot u (u.1.succAbove j)
    rw [free,free]
    by_cases he : u.1.succAbove j = 0 <;> simp [mirror,he,tick_rev]

theorem center_mirror (u : Cell n) : (mirror u).center = flip u.center := by
  rw [center,pivot_mirror,flip_norm,center,flip_smul]

theorem center_ne (u : Cell n) : center u 0 ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pivot_pos u).ne') (component_ne u 0)

theorem mirror_side (u : Cell n) : (mirror u).center ∈ half ↔ u.center ∉ half := by
  rw [center_mirror]
  change 0 < -center u 0 ↔ ¬0 < center u 0
  rw [neg_pos,not_lt]
  exact (lt_iff_le_and_ne.trans (and_iff_left (center_ne u)))

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
