module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Table
import Mathlib.Tactic.Abel

/-! Tables with at most one double label, large-charge/tensorhardy.md, 从标签交换到逐腿权.
Without double labels the pairs are extracted by exchange with the empty table, and
one double label is extracted together with its two partners. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}
  {T U R : Multiset (Leg I O)}

/-- The constant for `n` ordinary pairs. -/
def base (n : ℕ) (K : ℝ) : ℝ := n.factorial * K^n

/-- The constant for tables of at most `c` legs with one double label. -/
def sole (c : ℕ) (K : ℝ) : ℝ := K^2 * (c+1)^2 * base c K

theorem base_pos (hK : 1 ≤ K) (n : ℕ) : 0 < base n K := by
  have : 0 < n.factorial := n.factorial_pos
  unfold base
  positivity

theorem base_mono (hK : 1 ≤ K) {m n : ℕ} (h : m ≤ n) : base m K ≤ base n K := by
  have : m.factorial ≤ n.factorial := Nat.factorial_le h
  unfold base
  gcongr

theorem base_le_sole (hK : 1 ≤ K) (c : ℕ) : base c K ≤ sole c K := by
  refine le_mul_of_one_le_left (base_pos hK c).le (one_le_mul_of_one_le_of_one_le ?_ ?_)
  · exact one_le_pow₀ hK
  · exact one_le_pow₀ (by have : (0:ℝ) ≤ c := c.cast_nonneg
                          linarith)

theorem pairing (h : Weighted F A D B w n K L) (hL : 1 ≤ L) {a b : Leg I O}
    (ht : Table {a} {b}) (ha : centre a ∈ s) (hb : centre b ∈ s) :
    F {a} {b} ≤ weight assisted A D B w s {a,b} := by
  by_cases hc : centre a = centre b
  · cases a with
    | fix i =>
      cases b with
      | fix k =>
        obtain rfl : i = k := by simpa [centre] using hc
        simpa using ht.sign i
      | aux k =>
        obtain rfl : i = k := by simpa [centre] using hc
        rw [h.dipole]
        exact (dipole_weight (h.pos i).1.le ha).le
      | free o => simp [centre] at hc
    | aux i =>
      cases b with
      | fix k =>
        obtain rfl : i = k := by simpa [centre] using hc
        rw [h.flip,h.dipole,Multiset.pair_comm]
        exact (dipole_weight (h.pos i).1.le ha).le
      | aux k =>
        obtain rfl : i = k := by simpa [centre] using hc
        simpa using ht.sign i
      | free o => simp [centre] at hc
    | free o =>
      cases b with
      | fix k => simp [centre] at hc
      | aux k => simp [centre] at hc
      | free p =>
        obtain rfl : o = p := by simpa [centre] using hc
        simpa using ht.free o
  · refine (h.cross a b hc).trans ?_
    rw [price_weight (A := A) (B := B) ha,price_weight (A := A) (B := B) hb]
    refine weight_mul h hL fun i => .inl ?_
    simp only [Multiset.count_singleton]
    split_ifs with hi hk <;> try omega
    exact (hc (hi ▸ hk ▸ rfl)).elim

/-- The upper bound for tables without double label, the case `无双荷`. -/
theorem plain (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) (T U : Multiset (Leg I O))
    (ht : Table T U) (hs : Within s (T+U)) (hf : ∀ i, T.count (fix i) + U.count (fix i) ≤ 1)
    (hn : (T+U).card ≤ n) :
    F T U ≤ base T.card K * weight assisted A D B w s (T+U) := by
  induction T using Multiset.induction generalizing U with
  | empty =>
    by_cases hU : U = 0
    · subst hU
      simp [h.empty,weight_zero,base]
    · rw [h.neutral _ _ (by simpa using (Multiset.card_eq_zero.not.mpr hU) ∘ Eq.symm)]
      exact mul_nonneg (base_pos hK _).le (weight_nonneg h hL good_assisted _)
  | cons x T ih =>
    by_cases hc : (x::ₘT).card = U.card
    swap
    · rw [h.neutral _ _ hc]
      exact mul_nonneg (base_pos hK _).le (weight_nonneg h hL good_assisted _)
    have he := h.exchange 0 0 (x::ₘT) U 0 0 (by simpa using hn) (by simp) x (Multiset.mem_cons_self _ _)
    simp only [zero_add,Multiset.erase_cons_head,Multiset.map_zero,Multiset.sum_zero,add_zero,
      h.empty,mul_one,Multiset.cons_zero] at he
    refine he.trans ((mul_le_mul_of_nonneg_left (sum_le U _
      (c := base T.card K * weight assisted A D B w s (x::ₘT+U)) ?_) (by linarith)).trans_eq ?_)
    · intro y hy
      obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [Multiset.erase_cons_head]
      have hr : x::ₘT+y::ₘV = T+V+{x,y} := by
        simp only [← Multiset.singleton_add,Multiset.insert_eq_cons]; abel
      have h₁ := ih V (ht.mono (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _))
        (hs.mono (by rw [hr]; exact Multiset.subset_of_le (Multiset.le_add_right _ _)))
        (fun i => by have := hf i; simp only [Multiset.count_cons] at this; omega)
        (by simp only [Multiset.card_add,Multiset.card_cons] at hn ⊢; omega)
      have h₂ := pairing h hL (ht.mono (P := {x}) (Q := {y}) (by simp) (by simp))
        (hs x (by simp)) (hs y (by simp))
      refine (mul_le_mul h₁ h₂ (h.nonneg _ _) (mul_nonneg (base_pos hK _).le
        (weight_nonneg h hL good_assisted _))).trans ?_
      rw [mul_assoc,hr]
      refine mul_le_mul_of_nonneg_left (weight_mul h hL fun i => .inl ?_) (base_pos hK _).le
      have := hf i
      rw [← Multiset.count_add,hr] at this
      rwa [← Multiset.count_add]
    · rw [← hc,Multiset.card_cons,base,base,Nat.factorial_succ]
      push_cast
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
