module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Visit

/-! If a Gaussian site in the parent survives the omission, its
reopening box lies entirely inside the parent and avoids the two
true screens. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Budget.Geometry
open NonGaussian.Encounter (cube mem_cube)

variable {x y z : Site} {d k : ℕ}

private theorem touch_face (hx : x ∈ cube (corner d z) d)
    (i : Fin 3) (a : ℤ) (ha : a = corner d z i ∨ a = corner d z i + d - 1)
    (hd : |x i - a| ≤ (k:ℤ)) :
    x ∈ halo (border d 1 z) k := by
  let u := Function.update x i a
  refine mem_halo.mpr ⟨u,mem_sdiff.mpr ⟨mem_cube.mpr ?_,?_⟩,?_⟩
  · intro j
    by_cases he : j = i
    · subst j
      simp only [u,Function.update_self]
      have := mem_cube.mp hx i
      omega
    simp only [u,Function.update_of_ne he]
    exact mem_cube.mp hx j
  · intro h
    have h₁ := mem_cube.mp h i
    simp only [u,Function.update_self] at h₁
    omega
  rw [dist_pi_le_iff (Nat.cast_nonneg _)]
  intro j
  by_cases he : j = i
  · subst j
    rw [Int.dist_eq]
    simp only [u,Function.update_self]
    exact_mod_cast hd
  simp only [u,Function.update_of_ne he,dist_self,Nat.cast_nonneg]

private theorem inset_open (hx : x ∈ inner d 1 z)
    (h : x ∉ halo (border d 1 z) k) (hy : y ∈ move x (box k)) :
    y ∈ inner d 1 z := by
  have hc := inner_subset d 1 z hx
  refine mem_cube.mpr fun i => ?_
  have hd := (dist_pi_le_iff (Nat.cast_nonneg _)).mp (Bridge.in_cube.mp hy) i
  rw [Int.dist_eq] at hd
  have he := abs_le.mp (show |y i - x i| ≤ (k:ℤ) by exact_mod_cast hd)
  have hh := mem_cube.mp hx i
  by_contra hn
  have ha : |x i - corner d z i| ≤ (k:ℤ) ∨
      |x i - (corner d z i + d - 1)| ≤ (k:ℤ) := by
    rw [abs_le,abs_le]
    omega
  rcases ha with ha|ha
  · exact h (touch_face hc i _ (Or.inl rfl) ha)
  exact h (touch_face hc i _ (Or.inr rfl) ha)

namespace Visit

open Scale

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U : Finset Site} (q : t.Visit U)


theorem white_open (hx : x ∈ q.T) (hc : x ∉ q.cut) :
    move x (box (t.reopen q.i)) ⊆ q.T \ q.Q := by
  intro y hy
  have h : x ∉ halo q.Z (t.reopen q.i) :=
    fun hx => hc (halo_mono (subset_union_right (s₁ := q.Q))
      (show t.reopen q.i ≤ 16 * t.reopen q.i by omega) hx)
  refine mem_sdiff.mpr ⟨inset_open hx h hy,fun hz => hc ?_⟩
  exact mem_halo.mpr ⟨y,mem_union_left _ hz,((dist_comm x y).trans_le
    (Bridge.in_cube.mp hy)).trans (Nat.cast_le.mpr (by omega))⟩

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
