module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conditional price of circular layers

At every dyadic length collect the sites according to the cell
containing their planar projection. The height variation in one
cell is small enough for the same block estimate on either sheet.
The cell count is linear in the disk diameter divided by the gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound.Round

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy.Sweep
open Plane (sample)
open Prior Prior.Square

namespace Frame

variable (F : Frame) {n : ℕ} {C d : ℝ} {J P Q : Finset QFTModel.ONModel3D.Site}

/-- Total number of cells over all dyadic lengths. -/
def grid (d : ℝ) (N : ℕ) : Finset (Σ _ : ℕ, ℤ × ℤ) :=
  (Finset.range N).sigma fun j => cells F.r (2 ^ j * d)

theorem grid_card (hd : 0 < d) {N : ℕ} (hN : (N : ℝ) ≤ 2 * (1 + F.size / d) + 1) :
    ((F.grid d N).card : ℝ) ≤ 5 * 1028 ^ 2 * (1 + F.size / d) := by
  have hr := F.size_nonneg
  rw [grid, Finset.card_sigma, Nat.cast_sum]
  have hs : ∀ j ∈ Finset.range N,
      ((cells F.r (2 ^ j * d)).card : ℝ) ≤
        1028 ^ 2 * (1 + F.size / d / 2 ^ j) := by
    intro j _
    have he : 0 < 2 ^ j * d := by positivity
    rw [div_div, mul_comm d]
    exact card_cells he F.hr
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.mul_sum]
  linarith [dyadic_sum (div_nonneg hr hd.le) hN]

/-- Conditional information of a set whose sites have a length bounded
by their distance to the other set. -/
theorem cost (hd : 192 < d) (hC : 0 ≤ C) (hB : Blocked n C) (hn : F.extent (18 * (F.size + d)) ≤ n)
    (hJ : J ⊆ box n) (hP : P ⊆ box n) (hQ : Q ⊆ box n) (hc : Sheet.Covered 2 1 (J ∪ P))
    (hPJ : Disjoint P J) (hQJ : Disjoint Q J) (hPQ : Disjoint P Q)
    (r : QFTModel.ONModel3D.Site → ℝ)
    (low : ∀ p ∈ P, d ≤ r p) (high : ∀ p ∈ P, r p ≤ 2 * (F.size + d))
    (near : ∀ p ∈ P, |F.v p| ≤ r p) (up : ∀ p ∈ P, |(p 0 : ℝ)| ≤ r p)
    (far : ∀ p ∈ P, ∀ q ∈ Q, r p ≤ 16 * ‖p - q‖)
    (flat : ∀ p ∈ P, ∀ q ∈ P, |(p 0 : ℝ) - q 0| ≤
      ‖position F.ω (below p) - position F.ω (below q)‖ + 2) :
    cmi (sample n) J P Q ≤ 5 * 1028 ^ 2 * C * (1 + F.size / d) := by
  have hd0 : 0 < d := by linarith
  have hr := F.size_nonneg
  have ha : 0 ≤ F.size / d := by positivity
  let N := ⌊2 * (1 + F.size / d)⌋₊ + 1
  have hN : (N : ℝ) ≤ 2 * (1 + F.size / d) + 1 := by
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  let c (p : QFTModel.ONModel3D.Site) : Σ _ : ℕ, ℤ × ℤ :=
    ⟨scale d (r p), cell F.r (2 ^ scale d (r p) * d) (position F.ω (below p))⟩
  have hm : ∀ p ∈ P, c p ∈ F.grid d N := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := scale_spec hd0 (low p hp)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),
      mem_cells (by positivity) F.hr ((near p hp).trans h₂.le)⟩
    have h₃ : (scale d (r p) : ℝ) < 2 ^ scale d (r p) := by exact_mod_cast Nat.lt_two_pow_self
    have h₄ : (2:ℝ) ^ scale d (r p) ≤ 2 * (1 + F.size / d) := by
      have h := (le_div_iff₀ hd0).mpr (h₁.trans (high p hp))
      refine h.trans_eq ?_
      field_simp
      ring
    exact h₃.le.trans h₄
  rw [cmi_eq]
  refine (blocks (entropy (sample n)) J P Q (F.grid d N) c hC hPJ hm ?_).trans ?_
  · rintro ⟨j, k⟩ _ I hJI hIJ hdis ⟨o, ho⟩
    obtain ⟨hoP, hco⟩ := Finset.mem_filter.mp ho
    have hj : scale d (r o) = j := congrArg Sigma.fst hco
    obtain ⟨h₁, h₂⟩ := scale_spec hd0 (low o hoP)
    rw [hj] at h₁ h₂
    let e := 2 ^ j * d
    have he : 192 < e := by
      have : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      unfold e
      nlinarith only [hd, this]
    let s := ⌈e / 64⌉₊ + 2
    have hs₁ : e / 64 + 2 ≤ s := by
      unfold s
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact add_le_add (Nat.le_ceil _) le_rfl
    have hs₂ : (s : ℝ) < e / 64 + 3 := by
      unfold s
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.ceil_lt_add_one (show 0 ≤ e / 64 by linarith)]
    have h₃ : (s : ℝ) ≤ r o := by linarith
    rw [← cmi_eq]
    refine hB s o (by unfold s; omega) ?_ I _ Q
      (hIJ.trans (Finset.union_subset hJ hP)) (hc.mono hIJ) ?_ hQ ?_ hdis ?_
    · intro q hq
      rw [mem_ball, Nat.cast_mul, Nat.cast_ofNat] at hq
      rw [mem_box]
      have h₄ := F.norm_le_extent (near o hoP) (up o hoP)
      have h₅ : ‖q‖ ≤ ‖q - o‖ + ‖o‖ := by simpa using norm_add_le (q - o) o
      have h₆ := high o hoP
      refine le_trans ?_ hn
      unfold extent at h₄ ⊢
      linarith
    · intro p hp
      obtain ⟨hpP, hcp⟩ := Finset.mem_filter.mp hp
      have hjp : scale d (r p) = j := congrArg Sigma.fst hcp
      have hcell : cell F.r e (position F.ω (below p)) = cell F.r e (position F.ω (below o)) := by
        have h := hcp.trans hco.symm
        simp only [c, hj, hjp] at h
        exact eq_of_heq (Sigma.mk.inj h).2
      have hz := near_of_cell (show 0 < e by linarith) F.hr ((near o hoP).trans h₂.le) hcell.symm
      rw [norm_sub_rev] at hz
      rw [mem_ball]
      exact norm_le_of (Nat.cast_nonneg _) F.ω (by linarith [flat p hpP o hoP]) (by linarith)
    · refine Finset.disjoint_left.mpr fun q hq hb => ?_
      rw [mem_ball, Nat.cast_mul, Nat.cast_ofNat] at hb
      have h := far o hoP q hq
      rw [norm_sub_rev] at h
      linarith
    · exact Finset.disjoint_of_subset_right hIJ (Finset.disjoint_union_right.mpr ⟨hQJ, hPQ.symm⟩)
  · have h := mul_le_mul_of_nonneg_right (F.grid_card hd0 hN) hC
    linarith

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound.Round
end
