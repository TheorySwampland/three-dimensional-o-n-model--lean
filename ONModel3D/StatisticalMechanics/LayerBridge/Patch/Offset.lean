module

public import ONModel3D.Definition
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-! Choice of a common periodic offset for the three coordinates in
os/vector/patch.md, lines 37–43. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Finset

def keep (l h : ℕ) (a : Site) (B : Finset Site) : Finset Site :=
  B.filter fun x => ∀ j : Fin 3, (h : ℤ) ≤ (x j - a j) % (2 * (l : ℤ) + 2) ∧
    (x j - a j) % (2 * (l : ℤ) + 2) ≤ 2 * (l : ℤ) - h

@[simp] theorem mem_keep {l h : ℕ} {a x : Site} {B : Finset Site} :
    x ∈ keep l h a B ↔ x ∈ B ∧ ∀ j : Fin 3,
      (h : ℤ) ≤ (x j - a j) % (2 * (l : ℤ) + 2) ∧
      (x j - a j) % (2 * (l : ℤ) + 2) ≤ 2 * (l : ℤ) - h :=
  mem_filter

variable {l h : ℕ}

private theorem discarded_offsets (hh : h ≤ l) (y : ℤ) :
    ((Ico 0 (2 * (l : ℤ) + 2)).filter fun a =>
      (y - a) % (2 * (l : ℤ) + 2) ∉ Icc (h : ℤ) (2 * (l : ℤ) - h)).card ≤ 2*h + 1 := by
  let d := 2 * (l : ℤ) + 2
  let P := Ico 0 d
  let U := Icc (h : ℤ) (2 * (l : ℤ) - h)
  have hd : 0 < d := by unfold d; omega
  have hu : U ⊆ P := by
    intro a ha
    have := mem_Icc.mp ha
    apply mem_Ico.mpr
    unfold d
    omega
  have hc : (P \ U).card = 2*h + 1 := by
    rw [card_sdiff_of_subset hu]
    unfold P U d
    rw [Int.card_Ico, Int.card_Icc]
    omega
  have hinv (a : ℤ) (ha : a ∈ P) : (y - (y - a) % d) % d = a := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, sub_sub_cancel]
    exact Int.emod_eq_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  rw [← hc]
  refine card_le_card_of_injOn (fun a => (y - a) % d) ?_ ?_
  · intro a ha
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩,
      (mem_filter.mp ha).2⟩
  · intro a ha b hb he
    exact (hinv a (mem_filter.mp ha).1).symm.trans
      ((congrArg (fun z => (y - z) % d) he).trans (hinv b (mem_filter.mp hb).1))

private theorem coordinate_offset (B : Finset Site) (hh : h ≤ l) (j : Fin 3) :
    ∃ a : ℤ, (2*l+2) * (B.filter fun x =>
      (x j - a) % (2 * (l : ℤ) + 2) ∉ Icc (h : ℤ) (2 * (l : ℤ) - h)).card ≤
        (2*h+1) * B.card := by
  let P := Ico 0 (2 * (l : ℤ) + 2)
  let U := Icc (h : ℤ) (2 * (l : ℤ) - h)
  let lost (a : ℤ) := B.filter fun x => (x j - a) % (2 * (l : ℤ) + 2) ∉ U
  have hc : P.card = 2*l+2 := by unfold P; rw [Int.card_Ico]; omega
  have hp : P.Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨a, _, ha⟩ := P.exists_min_image (fun i => (lost i).card) hp
  refine ⟨a, ?_⟩
  calc
    _ = ∑ _i ∈ P, (lost a).card := by rw [sum_const, hc, smul_eq_mul]
    _ ≤ ∑ i ∈ P, (lost i).card := sum_le_sum ha
    _ = ∑ x ∈ B, (P.filter fun i => (x j - i) % (2 * (l : ℤ) + 2) ∉ U).card := by
      simp only [lost, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ B, (2*h+1) := sum_le_sum fun x _ => discarded_offsets hh (x j)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem exists_offset (B : Finset Site) {l h : ℕ} (hh : h ≤ l) :
    ∃ a : Site, (2*l+2) * (B \ keep l h a B).card ≤ 3*(2*h+1)*B.card := by
  choose a ha using coordinate_offset B hh
  let lost (j : Fin 3) := B.filter fun x =>
    (x j - a j) % (2 * (l : ℤ) + 2) ∉ Icc (h : ℤ) (2 * (l : ℤ) - h)
  have hsub : B \ keep l h a B ⊆ univ.biUnion lost := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    have hu := not_forall.mp (fun ht => hn (mem_keep.mpr ⟨hx, ht⟩))
    obtain ⟨j, hj⟩ := hu
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hx, fun h' => hj (mem_Icc.mp h')⟩⟩
  refine ⟨a, ?_⟩
  calc
    _ ≤ (2*l+2) * ∑ j : Fin 3, (lost j).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _j : Fin 3, (2*h+1)*B.card := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => ha j
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
