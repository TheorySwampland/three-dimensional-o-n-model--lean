module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Slice
import Mathlib.Tactic.Ring

/-!
# Plane reflections and the three coordinate lines
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}

def reflect (i : Fin 3) (y x : Space) : Space :=
  WithLp.toLp 2 fun j => if j = i then 2*y j - x j else x j

theorem reflect_apply (i : Fin 3) (y x : Space) (j : Fin 3) :
    reflect i y x j = if j = i then 2*y j - x j else x j := rfl

@[simp] theorem reflect_twice (i : Fin 3) (y x : Space) :
    reflect i y (reflect i y x) = x := by
  ext j
  by_cases h : j = i <;> simp [reflect_apply,h]

theorem reflect_fixed (h : x i = y i) : reflect i y x = x := by
  ext j
  by_cases hj : j = i
  · rw [hj,reflect_apply,ite_eq_left rfl,h]
    ring
  rw [reflect_apply,ite_eq_right hj]

theorem reflect_dist (i : Fin 3) (y u v : Space) :
    dist (reflect i y u) (reflect i y v) = dist u v := by
  rw [dist_eq_norm,dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i <;> simp [reflect_apply,hj]
  ring

theorem reflect_isometry (i : Fin 3) (y : Space) : Isometry (reflect i y) :=
  Isometry.of_dist_eq (reflect_dist i y)

theorem reflect_line (i j : Fin 3) (y x : Space) (r : ℝ) :
    reflect i y (x + r • basis j) =
      reflect i y x + (if j = i then -r else r) • basis j := by
  ext k
  simp only [reflect_apply,PiLp.add_apply,PiLp.smul_apply,basis,PiLp.single_apply]
  by_cases h : k = j
  · subst k
    by_cases he : j = i <;> simp [he]
    ring
  simp [h]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
