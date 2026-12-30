module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Band
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count disjoint regions next to the pin set and discard expensive
walls. For a short gap a single wall of small cardinality suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset StatisticalMechanics Prior.Sheet

variable {c : Site} {J P T : Finset Site} {Q A : ℝ} {m n R s L : ℕ}

theorem Sparse.pack (h : Sparse J Q) (c : Site) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (D : Finset ℕ) (F : ℕ → Finset Site) (hd : (D : Set ℕ).PairwiseDisjoint F)
    (hb : ∀ j ∈ D, F j ⊆ move c (box (2*R)))
    (hn : ∀ j ∈ D, ∀ x ∈ F j, ∃ y ∈ J, dist x y ≤ L) :
    ∑ j ∈ D, ((F j).card : ℝ) ≤ Q * (R:ℝ)^2 * L := by
  have hc := h c R L hR hL (D.biUnion F) (biUnion_subset.mpr hb) fun x hx => by
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact hn j hj x hx
  rwa [card_biUnion hd,Nat.cast_sum] at hc

/-- At least half the layers have cost no larger than twice the mean. -/
theorem select_half (ha : 0 < A) (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i)
    (hf : ∑ i ∈ range (2*n), f i ≤ n*A) :
    ∃ u : Fin n ↪ ℕ, ∀ i, u i < 2*n ∧ f (u i) ≤ A := by
  classical
  let D := range (2*n)
  let S := D.filter fun i => f i ≤ A
  have hs : S ⊆ D := filter_subset _ _
  have ht : ((D \ S).card : ℝ) * A ≤ n*A := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
      (sdiff_subset : D \ S ⊆ D) (fun i _ _ => hp i)).trans hf)
    exact sum_le_sum fun i hi => (lt_of_not_ge fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)).le
  have hc : (D \ S).card ≤ n := by exact_mod_cast (le_of_mul_le_mul_right ht ha)
  have he := card_sdiff_add_card_eq_card hs
  rw [show D.card = 2*n from card_range _] at he
  have he' : Fintype.card (Fin n) ≤ Fintype.card ↥S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he'
  refine ⟨e.trans (Function.Embedding.subtype (· ∈ S)),fun i => ?_⟩
  obtain ⟨hi,hu⟩ := mem_filter.mp (e i).property
  exact ⟨mem_range.mp hi,hu⟩

def smallCost (Q : ℝ) := 4*2048*257*Q

theorem small_count (hn : 0 < n) (hr : R ≤ 2048*n^2) (hq : 0 ≤ Q) :
    Q * (R:ℝ)^2 * reach R n ≤ ((R/4+1 : ℕ):ℝ) * (smallCost Q * (n:ℝ)^3) := by
  have hs : R/(8*n) ≤ 256*n := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*n)
    exact (Nat.mul_div_le ..).trans (hr.trans_eq (by ring))
  have hl : (reach R n : ℝ) ≤ 257*n := by
    exact_mod_cast (show reach R n ≤ 257*n by unfold reach; omega)
  have h₁ : (R:ℝ) ≤ ((R/4+1 : ℕ):ℝ)*4 := by exact_mod_cast (show R ≤ (R/4+1)*4 by omega)
  have h₂ : (R:ℝ) ≤ 2048*(n:ℝ)^2 := by exact_mod_cast hr
  rw [sq]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
    (Nat.cast_nonneg _) (by positivity)) hq) hl (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  unfold smallCost
  ring

theorem Band.single (h : Band m c R J P T) (hs : Sparse J Q)
    (hn : 0 < n) (hr : R ≤ 2048*n^2) :
    ∃ s, Heights R s ∧ ((near c s R n J).card : ℝ) ≤ smallCost Q * (n:ℝ)^3 := by
  let D := range (R/4+1)
  let F := fun j => near c (R+R/4+j) R n J
  have hl (j) (hj : j ∈ D) : Heights R (R+R/4+j) := by
    have := mem_range.mp hj
    unfold Heights
    omega
  have hd : (D : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => ?_
    have h₁ := shell_dist (near_inside (show x ∈ near c (R+R/4+i) R n J from hi))
    have h₂ := shell_dist (near_inside (show x ∈ near c (R+R/4+j) R n J from hj))
    exact hij (Nat.add_left_cancel (Nat.cast_injective (R := ℝ) (add_right_cancel (h₁.symm.trans h₂))))
  have hc := hs.pack c h.pos (show 1 ≤ reach R n from Nat.succ_pos _) D F hd
    (fun j hj => near_inside.trans (h.shell_inside (hl j hj))) (fun _ _ _ hx => near_pin hn hx)
  have hb : ∑ j ∈ D, ((F j).card : ℝ) ≤ ∑ _j ∈ D, smallCost Q * (n:ℝ)^3 := by
    rw [sum_const,nsmul_eq_mul,show D.card = R/4+1 from card_range _]
    exact hc.trans (small_count hn hr hs.thin.nonneg)
  obtain ⟨j,hj,hc'⟩ := exists_le_of_sum_le (show D.Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos _)⟩) hb
  exact ⟨_,hl j hj,hc'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
