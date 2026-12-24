module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Trace
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NoncommRing

/-! The alternating word dominates the trace, continuity/fold-spectrum.md,
section 1. An alternating run at the end of one half doubles under a fold. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open Matrix

variable {P : Type*} [Fintype P] [DecidableEq P]
  {B : Finset (Matrix P P ℂ)} {m : ℕ} {b : Matrix P P ℂ}

theorem isWord_pow (hB : ∀ b ∈ B, bᴴ ∈ B) (hb : b ∈ B) (n : ℕ) :
    ∃ s, IsWord B (2 * n) s ∧ s.prod = (b * bᴴ)^n := by
  induction n with
  | zero => exact ⟨[], ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, he⟩ := ih
    refine ⟨b :: bᴴ :: s, ⟨by simp [hs.1]; ring, ?_⟩, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hb, hB b hb, hs.2⟩
    · rw [List.prod_cons, List.prod_cons, he, pow_succ', mul_assoc]

theorem conjTranspose_pow_self (b : Matrix P P ℂ) (n : ℕ) :
    ((b * bᴴ)^n)ᴴ = (b * bᴴ)^n := by
  rw [conjTranspose_pow, conjTranspose_mul, conjTranspose_conjTranspose]

private def Run (B : Finset (Matrix P P ℂ)) (m : ℕ) (q : ℝ) (e : ℕ) : Prop :=
  0 < e ∧ e ≤ m ∧ ∃ b ∈ B, ∃ s, IsWord B (2 * m - 2 * e) s ∧ q ≤ ‖trace ((b * bᴴ)^e * s.prod)‖

private theorem exists_split {n k : ℕ} {s : List (Matrix P P ℂ)} (hs : IsWord B (n + k) s) :
    ∃ s₁ s₂, IsWord B n s₁ ∧ IsWord B k s₂ ∧ s.prod = s₁.prod * s₂.prod := by
  refine ⟨s.take n, s.drop n, ⟨?_, fun c hc => hs.2 c (List.mem_of_mem_take hc)⟩,
    ⟨?_, fun c hc => hs.2 c (List.mem_of_mem_drop hc)⟩, ?_⟩
  · rw [List.length_take, hs.1]
    omega
  · rw [List.length_drop, hs.1]
    omega
  · rw [← List.prod_append, List.take_append_drop]

private theorem run_fold (hB : ∀ b ∈ B, bᴴ ∈ B) {q : ℝ}
    (hq : ∀ s, IsWord B (2 * m) s → ‖trace s.prod‖ ≤ q) {k e : ℕ} (he : 0 < e) (hk : k + e = m)
    (hb : b ∈ B) {c : Matrix P P ℂ} (hc : c * cᴴ = (b * bᴴ)^e)
    {s₁ s₂ : List (Matrix P P ℂ)} (h₁ : IsWord B m s₁) (h₂ : IsWord B k s₂)
    (h : q ≤ ‖trace (c * (s₁.prod * s₂.prod))‖) : Run B m q e := by
  have hx : q ≤ ‖trace (s₂.prod * c * s₁.prod)‖ := by
    rwa [mul_assoc, trace_mul_comm, mul_assoc]
  have h' := fold_le hq hB ⟨s₁, h₁, rfl⟩ hx
  refine ⟨he, by omega, b, hb, (s₂.map conjTranspose).reverse ++ s₂, ?_,
    h'.trans_eq (congrArg norm ?_)⟩
  · have := (h₂.star hB).append h₂
    rwa [show k + k = 2 * m - 2 * e by omega] at this
  · rw [List.prod_append, ← conjTranspose_list_prod, conjTranspose_mul, ← hc,
      show s₂.prod * c * (cᴴ * s₂.prodᴴ) = s₂.prod * (c * cᴴ * s₂.prodᴴ) by
        simp only [mul_assoc], trace_mul_comm, mul_assoc]

theorem norm_trace_pow (b : Matrix P P ℂ) (m : ℕ) :
    ‖trace ((b * bᴴ)^m)‖ = (trace ((b * bᴴ)^m)).re := by
  rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
  · have h := norm_trace_mul_conjTranspose ((b * bᴴ)^k)
    rwa [conjTranspose_pow_self, ← pow_add, ← two_mul, ← hk] at h
  · have h := norm_trace_mul_conjTranspose ((b * bᴴ)^k * b)
    rwa [conjTranspose_mul, conjTranspose_pow_self, mul_assoc, ← mul_assoc b,
      ← pow_succ', ← pow_add, show k + (k + 1) = m by omega] at h

/-- A cyclic word of even length is dominated by the alternating word of one of
its letters. -/
theorem trace_chess (hm : 0 < m) (l : List (Matrix P P ℂ)) (hl : l.length = 2 * m) :
    ∃ b ∈ l, ‖trace l.prod‖ ≤ (trace ((b * bᴴ)^m)).re := by
  simp only [← norm_trace_pow]
  classical
  let B : Finset (Matrix P P ℂ) := l.toFinset ∪ l.toFinset.image conjTranspose
  have hB : ∀ b ∈ B, bᴴ ∈ B := by
    intro b hb
    simp only [B, Finset.mem_union, List.mem_toFinset, Finset.mem_image] at hb ⊢
    rcases hb with hb | ⟨c, hc, rfl⟩
    · exact .inr ⟨b, hb, rfl⟩
    · exact .inl (by rwa [conjTranspose_conjTranspose])
  have hlB : IsWord B (2 * m) l := ⟨hl, fun b hb => by simp [B, hb]⟩
  have hne : B.Nonempty := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (l := l) (by omega)
    exact ⟨b, hlB.2 b hb⟩
  obtain ⟨w, hw, hq⟩ := exists_max_word hne (2 * m)
  let q := ‖trace w.prod‖
  have h1 : Run B m q 1 := by
    obtain ⟨s, t, hs, ht, he⟩ := exists_split (n := 1) (k := m + (m - 1))
      (show IsWord B (1 + (m + (m - 1))) w by rwa [show 1 + (m + (m - 1)) = 2 * m by omega])
    obtain ⟨t₁, t₂, h₁, h₂, he'⟩ := exists_split ht
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hs.1
    refine run_fold (b := b) (c := b) hB hq one_pos (by omega) (hs.2 b (by simp))
      (pow_one _).symm h₁ h₂ ?_
    rw [← he', ← List.prod_singleton (x := b), ← he]
  let e := Nat.findGreatest (Run B m q) m
  have he : Run B m q e := Nat.findGreatest_spec (P := Run B m q) hm h1
  have hs : m ≤ 2 * e := by
    by_contra! hn
    obtain ⟨h0, hem, b, hb, s, hs, hle⟩ := he
    obtain ⟨s₁, s₂, h₁, h₂, hp⟩ := exists_split (n := m) (k := m - 2 * e)
      (by rwa [show m + (m - 2 * e) = 2 * m - 2 * e by omega])
    have hr : Run B m q (2 * e) := by
      refine run_fold (c := (b * bᴴ)^e) hB hq (by omega) (by omega) hb ?_ h₁ h₂ (by rwa [← hp])
      rw [conjTranspose_pow_self, ← pow_add, two_mul]
    have := Nat.le_findGreatest (P := Run B m q) (by omega : 2 * e ≤ m) hr
    change 2 * e ≤ e at this
    omega
  obtain ⟨h0, hem, b, hb, s, hs', hle⟩ := he
  have hf : q ≤ ‖trace ((b * bᴴ)^m)‖ := by
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · obtain ⟨t, ht, hp⟩ := isWord_pow hB hb (e - k)
      have h := fold_le (X := (b * bᴴ)^k) hq hB ⟨t ++ s, ?_, rfl⟩ ?_
      · rwa [conjTranspose_pow_self, ← pow_add, ← two_mul, ← hk] at h
      · have := ht.append hs'
        rwa [show 2 * (e - k) + (2 * m - 2 * e) = m by omega] at this
      · rwa [List.prod_append, hp, ← mul_assoc, ← pow_add, show k + (e - k) = e by omega]
    · obtain ⟨t, ht, hp⟩ := isWord_pow hB hb (e - k - 1)
      have hbt : IsWord B (1 + 2 * (e - k - 1)) ([bᴴ] ++ t) :=
        IsWord.append ⟨rfl, by simpa using hB b hb⟩ ht
      have h := fold_le (X := (b * bᴴ)^k * b) hq hB ⟨([bᴴ] ++ t) ++ s, ?_, rfl⟩ ?_
      · rwa [conjTranspose_mul, conjTranspose_pow_self, mul_assoc, ← mul_assoc b,
          ← pow_succ', ← pow_add, show k + (k + 1) = m by omega] at h
      · have := hbt.append hs'
        rwa [show 1 + 2 * (e - k - 1) + (2 * m - 2 * e) = m by omega] at this
      · rw [List.prod_append, List.prod_append, hp, List.prod_singleton]
        have hpow : (b * bᴴ)^k * b * (bᴴ * (b * bᴴ)^(e - k - 1) * s.prod) =
            (b * bᴴ)^e * s.prod := by
          rw [show e = k + (1 + (e - k - 1)) by omega, pow_add, pow_add, pow_one,
            show k + (1 + (e - k - 1)) - k - 1 = e - k - 1 by omega]
          simp only [mul_assoc]
        rwa [hpow]
  have hmain : ‖trace l.prod‖ ≤ ‖trace ((b * bᴴ)^m)‖ := (hq l hlB).trans hf
  simp only [B, Finset.mem_union, List.mem_toFinset, Finset.mem_image] at hb
  rcases hb with hb | ⟨c, hc, rfl⟩
  · exact ⟨b, hb, hmain⟩
  · refine ⟨c, hc, hmain.trans_eq (congrArg norm ?_)⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [conjTranspose_conjTranspose, pow_succ, ← mul_assoc, mul_pow_mul, trace_mul_comm,
      ← mul_assoc, ← pow_succ']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
