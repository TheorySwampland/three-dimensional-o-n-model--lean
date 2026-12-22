module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling.Order

/-! Four labelled external legs in large-charge/encounter.md (9).
The exclusion balls can overlap. Each removes at most one separated
slot, including mesh one where a strict unit ball is a singleton. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling

open Function
open scoped Classical

variable {m l : ℕ} {A : Finset Site} {first second : Site → ℕ}

private theorem eq_of_dist_lt_one {x y : Site} (h : dist x y < 1) : x = y := by
  funext i
  by_contra hn
  exact h.not_ge ((Int.pairwise_one_le_dist hn).trans (dist_le_pi_dist x y i))

private theorem same_ball {x y z : Site} (hl : 1 ≤ l)
    (hx : dist x z < (radius l : ℝ)) (hy : dist y z < (radius l : ℝ)) :
    dist x y < (l : ℝ) := by
  by_cases hr : radius l = 1
  · rw [hr, Nat.cast_one] at hx hy
    rw [eq_of_dist_lt_one hx, eq_of_dist_lt_one hy, dist_self]
    exact Nat.cast_pos.mpr hl
  · have hrr : (radius l : ℝ) + radius l ≤ (l : ℝ) := by
      exact_mod_cast (show radius l + radius l ≤ l by unfold radius at *; omega)
    have ht := dist_triangle_right x y z
    exact (ht.trans_lt (add_lt_add hx hy)).trans_le hrr

/-- Select m ordered marked sites, keeping every point away from each
of the four external labels. -/
theorem choose_slots {ι : Type*} [Fintype ι] (endpt : Fin 4 → Site)
    (h₁ : Set.InjOn first ↑A) (h₂ : Set.InjOn second ↑A)
    (hm : 0 < m) (hl : 1 ≤ l) (hcard : m^2 + 4 ≤ Fintype.card ι)
    {w : ι → Site} (hw : ∀ i, w i ∈ A)
    (hs : Pairwise fun i j => (l : ℝ) ≤ dist (w i) (w j)) :
    ∃ p : Fin m → ι, Injective p ∧ Good first second endpt l (w ∘ p) := by
  have hi : Injective w := by
    intro i j he
    by_contra hn
    have h : (l : ℝ) ≤ dist (w i) (w j) := hs hn
    rw [he, dist_self] at h
    exact (Nat.cast_pos.mpr hl : (0 : ℝ) < l).not_ge h
  let near (j : Fin 4) := Finset.univ.filter fun i => dist (w i) (endpt j) < (radius l : ℝ)
  have hnear (j) : (near j).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hix t htx => ?_
    by_contra hn
    exact (same_ball hl (Finset.mem_filter.mp hix).2 (Finset.mem_filter.mp htx).2).not_ge (hs hn)
  let bad := Finset.univ.biUnion near
  let S := Finset.univ \ bad
  have hbad : bad.card ≤ 4 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hnear j).trans ?_)
    simp
  have hc : m^2 ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    have h : S.card + bad.card = Fintype.card ι :=
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)).trans (Finset.card_univ)
    omega
  let z : S → Site := fun i => w i.val
  have hfirst : Injective (first ∘ z) :=
    fun i j he => Subtype.ext (hi (h₁ (hw i.val) (hw j.val) he))
  have hsecond : Injective (second ∘ z) :=
    fun i j he => Subtype.ext (hi (h₂ (hw i.val) (hw j.val) he))
  obtain ⟨a, ha, hb⟩ := two_orders hm hc hfirst hsecond
  let p : Fin m → ι := fun i => (a i).val
  have hp : Injective p := fun _ _ h => ha.injective (congrArg first (congrArg w h))
  refine ⟨p, hp, fun _ _ hij => hs (hp.ne hij), ?_, ha, hb⟩
  intro i j
  apply le_of_not_gt
  intro h
  exact (Finset.mem_sdiff.mp (a i).property).2
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling
end
