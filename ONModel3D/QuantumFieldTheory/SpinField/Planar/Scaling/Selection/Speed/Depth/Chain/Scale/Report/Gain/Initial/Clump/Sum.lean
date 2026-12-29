module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! The signed cost over the bad clumps and over their complement. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open Finset StatisticalMechanics
open scoped Classical

theorem sum_bound {X Y : Type*} {I S : Finset X} {P : Finset Y} {U : Y → Finset X}
    {K : ℕ} {η δ : ℝ} (T : X → ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hP : P.card ≤ K) (hsub : ∀ z ∈ P, U z ⊆ I)
    (hdis : Set.PairwiseDisjoint (P : Set Y) U)
    (hcover : ∀ x ∈ S, ∃ z ∈ P, x ∈ U z) (hgood : ∀ x ∈ I, x ∉ S → |T x| ≤ δ)
    (hcore : ∀ z ∈ P, |∑ x ∈ U z, T x| ≤ η) :
    |∑ x ∈ I, T x| ≤ (K : ℝ) * η + (I.card : ℝ) * δ := by
  let V := P.biUnion U
  have hVI : V ⊆ I := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hx
    exact hsub z hz hxz
  have hrest : |∑ x ∈ I \ V, T x| ≤ (I.card : ℝ) * δ := calc
    _ ≤ ∑ x ∈ I \ V, |T x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ I \ V, δ := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hxI, hxV⟩ := mem_sdiff.mp hx
      apply hgood x hxI
      intro hxS
      obtain ⟨z, hz, hxz⟩ := hcover x hxS
      exact hxV (mem_biUnion.mpr ⟨z, hz, hxz⟩)
    _ = ((I \ V).card : ℝ) * δ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hδ
  have hclumps : |∑ x ∈ V, T x| ≤ (K : ℝ) * η := calc
    _ = |∑ z ∈ P, ∑ x ∈ U z, T x| := by rw [sum_biUnion hdis]
    _ ≤ ∑ z ∈ P, |∑ x ∈ U z, T x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ P, η := sum_le_sum hcore
    _ = (P.card : ℝ) * η := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP) hη
  rw [← sum_sdiff hVI]
  exact (abs_add_le _ _).trans (by rw [add_comm]; exact add_le_add hclumps hrest)

private theorem in_cube {x z : Site} {n : ℕ} : x ∈ move z (box n) ↔ dist x z ≤ (n : ℝ) := by
  rw [dist_eq_norm, ← Critical.mem_box_norm]
  simpa using (mem_move (Λ := box n) z (x - z))

/-- It suffices to test cores whose surrounding annuli contain no bad site. -/
theorem signed {I S : Finset Site} {K : ℕ} {R η δ : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (T : Site → ℝ)
    (hn : ¬ ∃ Q : Finset Site, Q ⊆ S ∧ Q.card = K ∧
      (Q : Set Site).Pairwise (fun x y => R ≤ dist x y))
    (c u : Fin (K ^ 2 + 1) → ℕ) (hc : ∀ j, 10 * R ≤ (c j : ℝ)) (hu : ∀ j, c j ≤ u j)
    (hdis : Pairwise fun j k => Disjoint (Set.Icc ((c j : ℝ) / 10) (10 * (u j : ℝ)))
      (Set.Icc ((c k : ℝ) / 10) (10 * (u k : ℝ))))
    (hsub : ∀ j z, z ∈ S → move z (box (c j)) ⊆ I)
    (hgood : ∀ x ∈ I, x ∉ S → |T x| ≤ δ)
    (hlocal : ∀ j z, z ∈ S →
      (∀ x ∈ S, x ∈ move z (box (u j)) → x ∈ move z (box (c j))) →
      |∑ x ∈ move z (box (c j)), T x| ≤ η) :
    |∑ x ∈ I, T x| ≤ (K : ℝ) * η + (I.card : ℝ) * δ := by
  have hu' (j : Fin (K ^ 2 + 1)) : (c j : ℝ) ≤ (u j : ℝ) := Nat.cast_le.mpr (hu j)
  obtain ⟨j, P, hPS, hP, hfar, hcover⟩ :=
    choose S hR hn (fun j => c j) (fun j => u j) hc hu' hdis
  let U (z : Site) := move z (box (c j))
  refine sum_bound (U := U) T hη hδ hP (fun z hz => hsub j z (hPS hz)) ?_ ?_ hgood ?_
  · intro z hz w hw hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h₁ := in_cube.mp hx
    have h₂ := in_cube.mp hx'
    linarith only [h₁, h₂, dist_triangle_left z w x, hfar hz hw hne, hu' j,
      Nat.cast_nonneg (α := ℝ) (u j)]
  · intro x hx
    obtain ⟨z, hz, hdist, _⟩ := hcover x hx
    exact ⟨z, hz, in_cube.mpr (hdist.trans (by linarith [Nat.cast_nonneg (α := ℝ) (c j)]))⟩
  · intro z hz
    apply hlocal j z (hPS hz)
    intro x hx hxu
    obtain ⟨w, hw, hxw, hother⟩ := hcover x hx
    have he : z = w := by
      by_contra hne
      have hfar' := hother z hz hne
      linarith only [in_cube.mp hxu, hfar', Nat.cast_nonneg (α := ℝ) (u j)]
    rw [he]
    exact in_cube.mpr (hxw.trans (by linarith [Nat.cast_nonneg (α := ℝ) (c j)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
