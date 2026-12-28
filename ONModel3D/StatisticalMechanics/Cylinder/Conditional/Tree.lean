module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Reading
import Mathlib.Tactic

/-! The best of the three cuts gives a sum over the three trees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K A B E : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]
  {s t u : Finset T} {X Y Z : (T → Spin N) → (T → ℤˣ) → ℝ}


def tree (x y z : ℝ) := x * y + z * (x + y)

theorem tree_mono {x y z x' y' z' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ x') (hy' : y ≤ y') (hz' : z ≤ z') :
    tree x y z ≤ tree x' y' z' :=
  add_le_add (mul_le_mul hx' hy' hy (hx.trans hx'))
    (mul_le_mul hz' (add_le_add hx' hy') (add_nonneg hx hy) (hz.trans hz'))

theorem tree_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) :
    x ^ 2 + y ^ 2 ≤ tree x y z := by
  unfold tree
  linarith only [mul_nonneg hx hy, mul_le_mul_of_nonneg_right hxz hx,
    mul_le_mul_of_nonneg_right hyz hy]

theorem tree_of_three {r k x y z : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : r ≤ k * (x ^ 2 + y ^ 2)) (hb : r ≤ k * (x ^ 2 + z ^ 2))
    (hc : r ≤ k * (y ^ 2 + z ^ 2)) : r ≤ k * tree x y z := by
  rcases le_total (max x y) z with h | h
  · obtain ⟨hxz,hyz⟩ := max_le_iff.mp h
    exact ha.trans (mul_le_mul_of_nonneg_left (tree_le hx hy hxz hyz) hk)
  rcases le_total x y with h' | h'
  · rw [max_eq_right h'] at h
    exact (hb.trans (mul_le_mul_of_nonneg_left (tree_le hx hz h' h) hk)).trans_eq
      (by unfold tree; ring)
  · rw [max_eq_left h'] at h
    exact (hc.trans (mul_le_mul_of_nonneg_left (tree_le hy hz h' h) hk)).trans_eq
      (by unfold tree; ring)

theorem Budget.bound_third (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β)
    (hx : Reading X s A) (hy : Reading Y t B) (hz : Reading Z u E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    Bound μ (fun σ => third (action β p h) σ (X σ) (Y σ) (Z σ))
      (6 * (A * B * E) * tree (rect a s t) (rect a s u) (rect a t u)) := by
  have h₁ := ha.bound_cut hβ hy hz hx hB hE hA
  have h₂ := ha.bound_cut hβ hx hz hy hA hE hB
  have h₃ := ha.bound_cut hβ hx hy hz hA hB hE
  have he (σ : T → Spin N) :
      third (action β p h) σ (Y σ) (Z σ) (X σ) = third (action β p h) σ (X σ) (Y σ) (Z σ) := by
    rw [third_comm, third_swap]
  have hf (σ : T → Spin N) :=
    third_comm (action β p h) σ (X σ) (Z σ) (Y σ)
  simp_rw [he, ha.rect_comm t s, ha.rect_comm u s, show B * E * A = A * B * E by ring] at h₁
  simp_rw [hf, ha.rect_comm u t, show A * E * B = A * B * E by ring] at h₂
  exact ⟨h₃.continuous, tree_of_three (by positivity) (ha.rect_nonneg s t)
    (ha.rect_nonneg s u) (ha.rect_nonneg t u) h₁.norm h₂.norm h₃.norm⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
