module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sibling separation and the contribution of the opposite subtree to a
row of the inverse-distance sum, continuity/scalar-variance/path.md, lines 30–38. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadAt

variable {r n : ℕ} {C D : Finset Site} {p q : Site}

theorem apart (h : SpreadAt r n p C) (h' : SpreadAt r n q D)
    (hd : dist p q = 16 * ((16:ℝ)^n * r)) {u v : Site}
    (hu : u ∈ cells r C) (hv : v ∈ cells r D) :
    8 * ((16:ℝ)^n * r) ≤ dist u v := by
  have ht := dist_triangle4 p u v q
  rw [hd, dist_comm p u] at ht
  linarith [h.near u hu, h'.near v hv, dist_nonneg (x := u) (y := v)]

private theorem other (hr : 1 ≤ r) (h : SpreadAt r n p C) (h' : SpreadAt r n q D)
    (hd : dist p q = 16 * ((16:ℝ)^n * r)) {u : Site} (hu : u ∈ cells r C) :
    (∑ v ∈ cells r D, (1 + dist u v)⁻¹) ≤ 4 * (1/2:ℝ)^n * (r:ℝ)^2 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hpos : 0 < 8 * ((16:ℝ)^n * r) := by positivity
  refine (Finset.sum_le_card_nsmul _ _ _ (fun _ hv =>
    inv_anti₀ hpos ((h.apart h' hd hu hv).trans (le_add_of_nonneg_left zero_le_one)))).trans ?_
  rw [nsmul_eq_mul, cells_card h'.separated, h'.size, ← div_eq_mul_inv, div_le_iff₀ hpos]
  push_cast
  calc
    _ ≤ (8:ℝ)^n * (3 * r : ℝ)^3 := by
      gcongr
      · norm_num
      · linarith
    _ ≤ (8:ℝ)^n * (32 * (r:ℝ)^3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
      rw [show (8:ℝ) = 1/2 * 16 by norm_num, mul_pow]
      ring

theorem join (hr : 1 ≤ r) (h : SpreadAt r n p C) (h' : SpreadAt r n q D)
    (hd : dist p q = 16 * ((16:ℝ)^n * r)) : SpreadAt r (n+1) p (C ∪ D) := by
  have hdis : Disjoint (cells r C) (cells r D) := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    have hh := h.apart h' hd hu hv
    rw [dist_self] at hh
    exact (not_lt_of_ge hh) (by positivity)
  have hcd : Disjoint C D := Finset.disjoint_left.mpr fun _ hc hd' =>
    Finset.disjoint_left.mp hdis (center_mem_cells r hc) (center_mem_cells r hd')
  constructor
  · rw [Finset.card_union_of_disjoint hcd, h.size, h'.size, pow_succ, mul_two]
  · rw [Separated, Finset.coe_union]
    exact h.separated.union h'.separated fun _ hu _ hv _ =>
      hdis.mono (cell_subset hu) (cell_subset hv)
  · rw [cells_union, pow_succ]
    intro u hu
    have hn : 0 ≤ (16:ℝ)^n * r := by positivity
    rcases Finset.mem_union.mp hu with hc | hc
    · linarith [h.near u hc]
    · linarith [h'.near u hc, dist_triangle u q p, dist_comm p q]
  · rw [cells_union]
    intro u hu
    rw [Finset.sum_union hdis, pow_succ]
    rcases Finset.mem_union.mp hu with hc | hc
    · exact (add_le_add (h.energy u hc) (other hr h h' hd hc)).trans_eq (by ring)
    · exact (add_le_add (other hr h' h ((dist_comm q p).trans hd) hc)
        (h'.energy u hc)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadAt
end
