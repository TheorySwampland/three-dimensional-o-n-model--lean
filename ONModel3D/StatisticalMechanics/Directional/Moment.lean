module

public import ONModel3D.StatisticalMechanics.Directional.Direction
public import ONModel3D.StatisticalMechanics.Directional.Cube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Combining the two parts of the direction law gives the spherical
second and fourth moments in ising-ii/random.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open scoped InnerProductSpace

variable {N : ℕ+}

private theorem axes (w : Fin N → ℝ) (i j : Fin N) :
    (∑ z : Fin N × Bool, freq (N := N) (.inl z) * w z.1 *
      (axis z.1 z.2).val i * (axis z.1 z.2).val j) =
      if i = j then 2 * w i / ((N.val:ℝ) * (N.val+2)) else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_bool]
    by_cases h : i = j
    · subst j
      simp only [freq, axis_apply, sign, ↓reduceIte, Bool.false_eq_true]
      ring
    · simp [axis_apply,h,Ne.symm h]
  · intro k _ hk
    simp [axis_apply,Ne.symm hk]
  · simp

private theorem vertices_two (i j : Fin N) :
    (∑ ω : Fin N → Bool, freq (N := N) (.inr ω) * (vertex ω).val i * (vertex ω).val j) =
      (if i = j then 1 else 0) / ((N.val:ℝ)+2) := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have hω : 0 < (Fintype.card (Fin N → Bool):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let A := (N.val:ℝ) / ((N.val+2) * Fintype.card (Fin N → Bool))
  have h (ω : Fin N → Bool) :
      freq (N := N) (.inr ω) * (vertex ω).val i * (vertex ω).val j =
        A / (Real.sqrt N.val)^2 * (sign (ω i) * sign (ω j)) := by
    rw [vertex_apply,vertex_apply]
    change A * _ * _ = _
    ring
  simp only [h,← Finset.mul_sum, sum_sign_mul,Real.sq_sqrt hn.le]
  unfold A
  field_simp

private theorem vertices_four (s : Spin N) (i j : Fin N) :
    (∑ ω : Fin N → Bool, freq (N := N) (.inr ω) * ⟪(vertex ω).val,s.val⟫_ℝ ^ 2 *
      (vertex ω).val i * (vertex ω).val j) =
      (if i = j then 1 else 2 * s.val i * s.val j) / ((N.val:ℝ) * (N.val+2)) := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have hω : 0 < (Fintype.card (Fin N → Bool):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let A := (N.val:ℝ) / ((N.val+2) * Fintype.card (Fin N → Bool))
  have h (ω : Fin N → Bool) :
      freq (N := N) (.inr ω) * ⟪(vertex ω).val,s.val⟫_ℝ ^ 2 *
      (vertex ω).val i * (vertex ω).val j = A / ((Real.sqrt N.val)^2)^2 *
        ((∑ k, sign (ω k) * s.val k)^2 * sign (ω i) * sign (ω j)) := by
    rw [vertex_inner,vertex_apply,vertex_apply]
    change A * _ * _ * _ = _
    ring
  simp only [h, ← Finset.mul_sum, sum_cube, Real.sq_sqrt hn.le,
    ← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]
  unfold A
  field_simp

theorem second (i j : Fin N) :
    (∑ a : Dir N, freq a * (dir a).val i * (dir a).val j) =
      (if i = j then 1 else 0) / (N.val:ℝ) := by
  rw [Fintype.sum_sum_type]
  have h := axes (N := N) (fun _ => 1) i j
  simp only [mul_one] at h
  simp only [dir, h, vertices_two]
  by_cases he : i = j
  · have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
    rw [ite_eq_left he,ite_eq_left he]
    field_simp
    ring
  · simp [he]

theorem fourth (s : Spin N) (i j : Fin N) :
    (∑ a : Dir N, freq a * ⟪(dir a).val,s.val⟫_ℝ ^ 2 * (dir a).val i * (dir a).val j) =
      ((if i = j then 1 else 0) + 2*s.val i*s.val j) / ((N.val:ℝ)*(N.val+2)) := by
  rw [Fintype.sum_sum_type]
  have h := axes (N := N) (fun k => s.val k ^ 2) i j
  simp only [dir, vertices_four, axis_inner, mul_pow, sign_sq, one_mul, h]
  by_cases he : i = j
  · subst j
    simp only [↓reduceIte]
    ring
  · simp [he]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
