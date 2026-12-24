module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Among many separated spheres around a site one has no expensive point. An
expensive point of a sphere needs a cost ζ in the box of radius J around it, and
the boxes of different spheres are disjoint, continuity/span.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {i u v z : Site} {J l m r n h : ℕ} {t f : Site → ℝ} {M ζ : ℝ}

/-- Boxes around points of two separated spheres are disjoint. -/
theorem sphere_disjoint (hu : u ∈ sphere i l) (hv : v ∈ sphere i m) (h : l + 2 * J < m) :
    Disjoint (move u (box J)) (move v (box J)) := by
  refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
  obtain ⟨j, hj⟩ := (mem_sphere.mp hv).2
  have h3 := abs_le.mp ((mem_sphere.mp hu).1 j)
  have h4 := abs_le.mp (mem_window.mp h1 j)
  have h5 := abs_le.mp (mem_window.mp h2 j)
  have h6 : (l:ℤ) + 2 * J < m := by exact_mod_cast h
  rcases abs_choice (v j - i j) with h7 | h7 <;> rw [h7] at hj <;>
    linarith only [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6, hj]

/-- One of h spheres has no point with a cost above 2 ζ. -/
theorem exists_quiet (ht : ∀ z, 0 ≤ t z) (hM : ∑ z ∈ move i (box r), t z ≤ M)
    (hr : n + h * (2 * J + 1) + J ≤ r) (hh : M < h * ζ)
    (hf : ∀ u ∈ move i (box (n + h * (2 * J + 1))), f u ≤ ∑ z ∈ move u (box J), t z + ζ) :
    ∃ l, n ≤ l ∧ l ≤ n + h * (2 * J + 1) ∧ ∀ z ∈ sphere i l, f z ≤ 2 * ζ := by
  by_contra hn
  push Not at hn
  let q (k : ℕ) : ℕ := n + k * (2 * J + 1)
  have hq (k : ℕ) (hk : k < h) : q k ≤ n + h * (2 * J + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hk.le) _
  have h1 (k : Fin h) : ∃ z ∈ sphere i (q k), 2 * ζ < f z := hn (q k) (Nat.le_add_right _ _) (hq k k.2)
  choose z hz hzf using h1
  have hm (k : Fin h) : z k ∈ move i (box (n + h * (2 * J + 1))) :=
    window_mono (hq k k.2) (Finset.mem_filter.mp (hz k)).1
  have hd : (Set.univ : Set (Fin h)).PairwiseDisjoint fun k => move (z k) (box J) := by
    have key {a b : Fin h} (hab : a < b) : Disjoint (move (z a) (box J)) (move (z b) (box J)) := by
      refine sphere_disjoint (hz a) (hz b) ?_
      have h2 : (a:ℕ) + 1 ≤ b := hab
      have h3 := Nat.mul_le_mul_right (2 * J + 1) h2
      simp only [q]
      rw [add_mul] at h3
      omega
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h2 | h2
    · exact key h2
    · exact (key h2).symm
  have h2 : ∑ k : Fin h, ∑ w ∈ move (z k) (box J), t w ≤ ∑ w ∈ move i (box r), t w := by
    rw [← Finset.sum_biUnion (by simpa using hd)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => ht w
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hw
    refine mem_window.mpr fun j => ?_
    have h3 := mem_window.mp hk j
    have h4 := mem_window.mp (hm k) j
    have h5 := abs_sub_le (w j) (z k j) (i j)
    have h6 : ((n + h * (2 * J + 1) : ℕ) : ℤ) + J ≤ r := by exact_mod_cast hr
    linarith only [h3, h4, h5, h6]
  have h3 : (h:ℝ) * ζ ≤ ∑ k : Fin h, ∑ w ∈ move (z k) (box J), t w := by
    have h4 := Finset.card_nsmul_le_sum Finset.univ
      (fun k : Fin h => ∑ w ∈ move (z k) (box J), t w) ζ fun k _ => by
        linarith only [hf (z k) (hm k), hzf k]
    rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  linarith only [h2, h3, hM, hh]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
