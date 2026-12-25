module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Kept
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Basic

/-! The law of binary reports with a given predictable drift, as a tree on the records. The
kept law of the reports, stopped before a drift leaves the bound, has this form; the estimates of
positive/single.md are made in this law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset
open Report (Record Known Same sign block mem_block)

variable {K : ℕ}

/-- A predictable drift of at most one half. -/
structure Chance (K : ℕ) where
  drift : Fin K → Record K → ℝ
  known : ∀ i, Known i.val (drift i)
  small : ∀ i ξ, |drift i ξ| ≤ 1/2

namespace Chance

variable (C : Chance K) {k : ℕ} {ξ : Record K}

/-- The probability of the first `k` reports. -/
def path (k : ℕ) (ξ : Record K) : ℝ := ∏ i : Fin K with i.val < k, (1 + sign (ξ i) * C.drift i ξ) / 2

theorem factor_bounds (i : Fin K) (ξ : Record K) :
    1/4 ≤ (1 + sign (ξ i) * C.drift i ξ) / 2 ∧ (1 + sign (ξ i) * C.drift i ξ) / 2 ≤ 3/4 := by
  have h1 := abs_le.mp (C.small i ξ)
  rcases Report.sign_eq (ξ i) with h | h <;> rw [h] <;> constructor <;> linarith

theorem path_pos (k : ℕ) (ξ : Record K) : 0 < C.path k ξ :=
  prod_pos fun i _ => by linarith [(C.factor_bounds i ξ).1]

theorem path_succ (i : Fin K) (ξ : Record K) :
    C.path (i.val+1) ξ = C.path i.val ξ * ((1 + sign (ξ i) * C.drift i ξ) / 2) := by
  have h1 : (univ.filter fun l : Fin K => l.val < i.val+1) =
      insert i (univ.filter fun l : Fin K => l.val < i.val) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [path, h1, prod_insert (by simp), mul_comm]
  rfl

theorem known_path (k : ℕ) : Known k (C.path k) := fun ξ ξ' h => by
  refine prod_congr rfl fun i hi => ?_
  have hi' := (mem_filter.mp hi).2
  rw [h i hi', C.known i ξ ξ' (h.mono hi'.le)]

/-- The probabilities of the records of a cell sum up to the probability of the cell. -/
theorem sum_path (hk : k ≤ K) : ∀ ξ, ∑ ξ' ∈ block k ξ, C.path K ξ' = C.path k ξ := by
  induction hk using Nat.decreasingInduction with
  | self => intro ξ; rw [Report.block_top, sum_singleton]
  | of_succ k hk ih =>
    intro ξ
    let i : Fin K := ⟨k,hk⟩
    let ξ' := Function.update ξ i (!ξ i)
    have hs : Same k ξ ξ' := fun l hl => by
      simp only [ξ']
      rw [Function.update_of_ne]
      intro h; rw [h] at hl; exact lt_irrefl _ hl
    have h1 := Report.sum_block_succ i ξ (C.path K)
    have h2 := Report.sum_block_succ i ξ' (C.path K)
    have h3 : ξ' i = !ξ i := Function.update_self _ _ _
    rw [show block i.val ξ' = block i.val ξ from (Report.block_congr hs).symm, h3,
      Report.sign_not] at h2
    have h4 := ih ξ
    have h5 := ih ξ'
    have h6 := C.path_succ i ξ
    have h7 := C.path_succ i ξ'
    rw [← C.known_path k ξ ξ' hs, ← C.known i ξ ξ' hs, h3, Report.sign_not] at h7
    change ∑ ξ' ∈ block (i.val+1) ξ, C.path K ξ' = C.path (i.val+1) ξ at h4
    change ∑ ξ' ∈ block (i.val+1) ξ', C.path K ξ' = C.path (i.val+1) ξ' at h5
    rw [h4, h6] at h1
    rw [h5, h7] at h2
    change ∑ ξ' ∈ block i.val ξ, C.path K ξ' = C.path i.val ξ
    linarith

/-- The tree of the reports. -/
def tree : Schatten.Tree (Record K) where
  weight := C.path K
  pos := C.path_pos K
  total := by
    have h := C.sum_path (Nat.zero_le K) default
    rw [Report.block_zero] at h
    rw [h, path]
    simp
  same := Same
  equiv k := ⟨Same.refl k, Same.symm, Same.trans⟩
  anti h _ _ := Same.mono h

theorem tree_mass (hk : k ≤ K) (ξ : Record K) : C.tree.mass k ξ = C.path k ξ := C.sum_path hk ξ

theorem tree_regular : C.tree.Regular (1/4) := fun k ξ => by
  rcases lt_or_ge k K with hk | hk
  · rw [C.tree_mass hk.le, C.tree_mass (k := k+1) hk, C.path_succ ⟨k,hk⟩ ξ]
    have h1 := (C.factor_bounds ⟨k,hk⟩ ξ).1
    have h2 := C.path_pos k ξ
    change 1/4 * C.path k ξ ≤ C.path k ξ * _
    nlinarith
  · have h1 : C.tree.mass (k+1) ξ = C.tree.mass k ξ := by
      change ∑ ξ' ∈ block (k+1) ξ, C.path K ξ' = ∑ ξ' ∈ block k ξ, C.path K ξ'
      rw [Report.block_of_le hk, Report.block_of_le (hk.trans (Nat.le_succ k))]
    have h2 := (C.tree.mass_pos k ξ).le
    rw [h1]; linarith

/-- The centered reports. -/
def noise (k : ℕ) (ξ : Record K) : ℝ :=
  if h : k < K then sign (ξ ⟨k,h⟩) - C.drift ⟨k,h⟩ ξ else 0

theorem noise_eq (i : Fin K) (ξ : Record K) : C.noise i.val ξ = sign (ξ i) - C.drift i ξ := by
  rw [noise, dite_eq_left i.isLt]

theorem cond_noise (i : Fin K) (ξ : Record K) : C.tree.cond i.val (C.noise i.val) ξ = 0 := by
  have h1 := Report.sum_block_succ i ξ (C.path K)
  have h2 := C.sum_path i.isLt.le ξ
  have h3 := C.sum_path (k := i.val+1) i.isLt ξ
  have h4 : sign (ξ i) * sign (ξ i) = 1 := Report.sign_mul_self _
  rw [h2, h3, C.path_succ] at h1
  have h5 : ∑ ξ' ∈ block i.val ξ, C.path K ξ' * sign (ξ' i) = C.path i.val ξ * C.drift i ξ := by
    linear_combination (-sign (ξ i)) * h1 +
      (C.path i.val ξ * C.drift i ξ - ∑ ξ' ∈ block i.val ξ, C.path K ξ' * sign (ξ' i)) * h4
  change (C.tree.mass i.val ξ)⁻¹ * ∑ ξ' ∈ block i.val ξ, C.path K ξ' * C.noise i.val ξ' = 0
  have h6 : ∑ ξ' ∈ block i.val ξ, C.path K ξ' * C.noise i.val ξ' =
      ∑ ξ' ∈ block i.val ξ, C.path K ξ' * sign (ξ' i) -
        C.drift i ξ * ∑ ξ' ∈ block i.val ξ, C.path K ξ' := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ξ' h => ?_
    rw [C.noise_eq, C.known i ξ ξ' (mem_block.mp h)]
    ring
  rw [h6, h5, h2]
  ring

theorem is_noise : Row.Noise C.tree K C.noise := by
  have hb (i : Fin K) (ξ : Record K) : 1/2 ≤ |C.noise i.val ξ| ∧ |C.noise i.val ξ| ≤ 3/2 := by
    have h1 := abs_le.mp (C.small i ξ)
    rw [C.noise_eq]
    rcases Report.sign_eq (ξ i) with h | h <;> rw [h]
    · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  refine ⟨fun k hk ξ ξ' h => ?_, fun k hk X hX => ?_, fun k hk ξ => ?_, fun k hk ξ => ?_⟩
  · rw [C.noise_eq ⟨k,hk⟩ ξ, C.noise_eq ⟨k,hk⟩ ξ', C.known ⟨k,hk⟩ ξ ξ' (Same.mono (Nat.le_succ k) h)]
    congr 2
    exact h ⟨k,hk⟩ (Nat.lt_succ_self k)
  · have h2 := C.tree.mean_cond_mul k X (C.noise k)
    simp only [C.cond_noise ⟨k,hk⟩, mul_zero] at h2
    rw [Schatten.Tree.cond_of_known hX] at h2
    rw [h2, C.tree.mean_const]
  · rw [← sq_abs]; nlinarith [(hb ⟨k,hk⟩ ξ).1]
  · rw [← sq_abs]; nlinarith [(hb ⟨k,hk⟩ ξ).2, (hb ⟨k,hk⟩ ξ).1]

end Chance

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
