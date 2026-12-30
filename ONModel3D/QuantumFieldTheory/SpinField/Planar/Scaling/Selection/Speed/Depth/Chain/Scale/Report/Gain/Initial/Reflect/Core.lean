module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound a signed sum on a cube with a clear boundary, then
move the boundary for two records agreeing outside the inner cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset StatisticalMechanics
open scoped Classical

/-- Candidate core radii, annulus radii, and their common upper bound. -/
structure Bands (K : ℕ) where
  gap : ℝ
  span : ℕ
  core : Fin (K ^ 2 + 1) → ℕ
  edge : Fin (K ^ 2 + 1) → ℕ
  pos : 0 < gap
  small : ∀ j, 10 * gap ≤ (core j : ℝ)
  inside : ∀ j, core j ≤ edge j
  bound : ∀ j, edge j ≤ span
  apart : Pairwise fun j k =>
    Disjoint (Set.Icc ((core j : ℝ) / 10) (10 * (edge j : ℝ)))
      (Set.Icc ((core k : ℝ) / 10) (10 * (edge k : ℝ)))

variable {K : ℕ} {b : Bands K} {I S S' : Finset Site} {T T' : Site → ℝ} {η δ : ℝ}

/-- Every isolated core passes the signed test. -/
structure Calm (b : Bands K) (I S : Finset Site) (T : Site → ℝ) (η δ : ℝ) : Prop where
  sparse : Sparse K b.gap S
  quiet : ∀ x ∈ I, x ∉ S → |T x| ≤ δ
  tested : ∀ j z, z ∈ S →
    (∀ x ∈ S, x ∈ move z (box (b.edge j)) → x ∈ move z (box (b.core j))) →
    |∑ x ∈ move z (box (b.core j)), T x| ≤ η

theorem Bands.gap_le (b : Bands K) : b.gap ≤ (b.span : ℝ) := by
  have h : (b.core 0 : ℝ) ≤ b.span := Nat.cast_le.mpr ((b.inside 0).trans (b.bound 0))
  linarith only [b.pos, b.small 0, h]

theorem Calm.bound (h : Calm b I S T η δ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    {n : ℕ} (hn : box n ⊆ I) (hc : ∀ z ∈ S, z ∈ box n → ‖z‖ + (b.span : ℝ) ≤ (n : ℝ)) :
    |∑ i ∈ box n, T i| ≤ (K : ℝ) * η + (I.card : ℝ) * δ := by
  have hm (z : Site) (hz : z ∈ S ∩ box n) {r : ℕ} (hr : r ≤ b.span) :
      move z (box r) ⊆ box n := by
    intro x hx
    have he : x - z ∈ box r := (mem_move z (x - z)).mp (by simpa using hx)
    rw [Critical.mem_box_norm]
    have hx' : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by simpa using norm_add_le z (x-z)
    exact hx'.trans ((add_le_add le_rfl ((Critical.mem_box_norm.mp he).trans
      (Nat.cast_le.mpr hr))).trans (hc z (mem_inter.mp hz).1 (mem_inter.mp hz).2))
  refine le_trans (Clump.signed (I := box n) b.pos hη hδ T
    (h.sparse.mono (show S ∩ box n ⊆ S from inter_subset_left)) b.core b.edge b.small b.inside b.apart ?_ ?_ ?_) ?_
  · exact fun j z hz => hm z hz ((b.inside j).trans (b.bound j))
  · exact fun x hx hs => h.quiet x (hn hx) fun hs' => hs (mem_inter.mpr ⟨hs', hx⟩)
  · intro j z hz he
    exact h.tested j z (mem_inter.mp hz).1 fun x hx hx' =>
      he x (mem_inter.mpr ⟨hx, hm z hz (b.bound j) hx'⟩) hx'
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hn)) hδ)

/-- A common boundary charges only the cores, with one additional
small cost per site for the remaining readings. -/
theorem Calm.difference (h : Calm b I S T η δ) (h' : Calm b I S' T' η δ)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (a : ℕ) (hi : box (a + 2 * b.span * (2 * K)) ⊆ I)
    (he : ∀ i ∈ I, i ∉ box a → T i = T' i) :
    |(∑ i ∈ I, T i) - ∑ i ∈ I, T' i| ≤ 2 * ((K : ℝ) * η + (I.card : ℝ) * δ) := by
  obtain ⟨n, ha, hn, hc⟩ := common_radius h.sparse h'.sparse b.pos b.gap_le a
  have hsub := (Critical.Cut.box_subset hn).trans hi
  have h₁ := h.bound hη hδ hsub (fun x hx => hc x (mem_union_left _ hx))
  have h₂ := h'.bound hη hδ hsub (fun x hx => hc x (mem_union_right _ hx))
  have hh : (∑ i ∈ box n, (T i - T' i)) = ∑ i ∈ I, (T i - T' i) := by
    refine sum_subset hsub fun i hi hni => sub_eq_zero.mpr ?_
    exact he i hi fun hx => hni (Critical.Cut.box_subset ha hx)
  rw [← sum_sub_distrib, ← hh, sum_sub_distrib, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
