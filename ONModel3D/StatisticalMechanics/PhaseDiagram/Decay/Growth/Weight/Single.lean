module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Base
import Mathlib.Tactic.Abel

/-! One double label, large-charge/tensorhardy.md, 从标签交换到逐腿权. It is extracted
together with its two partners, and the other legs form a table of ordinary labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}
  {T U R : Multiset (Leg I O)}

theorem near_mul (h : Weighted F A D B w n K L) (hL : 1 ≤ L) {i : I} {a : Leg I O}
    (ha : a ≠ fix i) (hc : centre a ∈ s) (hi : R.count (fix i) = 2)
    (hr : ∀ k, R.count (fix k) ≤ 2) (hk : ∀ k, a = fix k → R.count (fix k) = 0) :
    near A D w i a * weight assisted A D B w s R ≤ weight assisted A D B w s (a::ₘR) := by
  by_cases h₀ : a = aux i
  · subst h₀
    have he : near A D w i (aux i) = √(A i) := by simp [near]
    rw [he,← prod_mark hc (√(A i)),weight,weight,← Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl fun z _ => ?_).le
    cases z with
    | inl k =>
      by_cases hk : k = i
      · subst hk
        simp [centre,factor,hi,assisted]
        ring
      · simp [centre,factor,hk]
    | inr o => simp [centre,factor]
  · have he : near A D w i a = price D w a := by
      cases a with
      | fix k => rfl
      | aux k =>
        have hk : k ≠ i := fun hk => h₀ (hk ▸ rfl)
        simp [near,price,hk]
      | free o => rfl
    rw [he,price_weight (A := A) (B := B) hc,mul_comm,← Multiset.singleton_add,
      add_comm {a} R]
    refine weight_mul h hL fun k => ?_
    have := hr k
    simp only [Multiset.count_singleton]
    split_ifs with e
    · have := hk k e.symm
      omega
    · omega

theorem double_weight {i : I} (hi : .inl i ∈ s) :
    B i = weight assisted A D B w s {fix i,fix i} := by
  rw [← prod_mark hi (B i)]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases z with
  | inl k =>
    by_cases hk : k = i
    · subst hk
      simp [factor,assisted]
    · simp [factor,assisted,ordinary,hk]
  | inr o => simp [factor]

/-- The double label with its two partners. -/
theorem triple_le (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) {i : I} {a b : Leg I O}
    (ha : a ≠ fix i) (hb : b ≠ fix i) (hi : .inl i ∈ s) (hca : centre a ∈ s) (hcb : centre b ∈ s)
    (hab : ∀ k, a = fix k → b ≠ fix k) :
    F {fix i,fix i} {a,b} ≤ K * weight assisted A D B w s (b::ₘa::ₘ{fix i,fix i}) := by
  have h₁ := near_mul (R := {fix i,fix i}) h hL ha hca (by simp)
    (fun k => (Multiset.count_le_card _ _).trans (by simp))
    (fun k e => by
      have : k ≠ i := fun he => ha (he ▸ e)
      simp [this])
  rw [← double_weight hi] at h₁
  have h₂ := near_mul (R := a::ₘ{fix i,fix i}) h hL hb hcb
    (by simp [Multiset.count_cons_of_ne ha.symm])
    (fun k => by
      by_cases hk : k = i
      · subst hk
        simp [Multiset.count_cons_of_ne ha.symm]
      · simp only [Multiset.count_cons,Multiset.insert_eq_cons,Multiset.count_singleton,
          fix.injEq,hk,ite_false]
        split_ifs <;> omega)
    (fun k e => by
      have : k ≠ i := fun he => hb (he ▸ e)
      have : a ≠ fix k := fun he => hab k he e
      rw [Multiset.count_cons_of_ne this.symm]
      simp [*])
  refine (h.triple i a b ha hb).trans ?_
  have := mul_le_mul_of_nonneg_left h₁ (h.near_nonneg i b)
  calc K * B i * near A D w i a * near A D w i b
      = K * (near A D w i b * (near A D w i a * B i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (this.trans h₂) (by linarith)

/-- The double label at `i` is extracted, the other labels are ordinary. -/
theorem extracted (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) {i : I}
    (ht : Table (fix i::ₘfix i::ₘT) U) (hs : Within s (fix i::ₘfix i::ₘT+U))
    (hf : ∀ k ≠ i, T.count (fix k) + U.count (fix k) ≤ 1)
    (hn : (fix i::ₘfix i::ₘT+U).card ≤ n) :
    F (fix i::ₘfix i::ₘT) U ≤
      K^2 * U.card^2 * base T.card K * weight assisted A D B w s (fix i::ₘfix i::ₘT+U) := by
  have hi : T.count (fix i) = 0 ∧ U.count (fix i) = 0 := by
    have h₁ := ht.sign i
    have h₂ := ht.few i
    simp only [Multiset.count_cons_self] at h₁ h₂
    omega
  have hz := weight_nonneg (s := s) h hL good_assisted (fix i::ₘfix i::ₘT+U)
  have hb := base_pos hK T.card
  let Z := K * base T.card K * weight assisted A D B w s (fix i::ₘfix i::ₘT+U)
  have hZ : 0 ≤ Z := by positivity
  refine (h.pair i T U hn).trans ((mul_le_mul_of_nonneg_left (sum_le U _ (c := U.card*Z) ?_)
    (by linarith)).trans_eq (by simp only [Z]; ring))
  intro y hy
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [Multiset.erase_cons_head]
  refine (sum_le V _ (c := Z) ?_).trans (mul_le_mul_of_nonneg_right (by simp) hZ)
  intro v hv
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [Multiset.erase_cons_head]
  have hy' : y ≠ fix i := fun e => by simp [e] at hi
  have hv' : v ≠ fix i := fun e => by simp [e,Multiset.count_cons] at hi
  have hr : fix i::ₘfix i::ₘT+y::ₘv::ₘV = v::ₘy::ₘ{fix i,fix i}+(T+V) := by
    simp only [← Multiset.singleton_add,Multiset.insert_eq_cons]; abel
  have h₁ := triple_le (s := s) h hL hK hy' hv' (hs (fix i) (by simp)) (hs y (by simp))
    (hs v (by simp)) (fun k e₁ e₂ => by
      have : k ≠ i := fun he => hy' (he ▸ e₁)
      have := hf k this
      simp only [e₁,e₂,Multiset.count_cons_self] at this
      omega)
  have h₂ := plain (s := s) h hL hK T V (ht.mono ((Multiset.le_cons_self _ _).trans
      (Multiset.le_cons_self _ _)) ((Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)))
    (hs.mono (by rw [hr]; exact Multiset.subset_of_le (Multiset.le_add_left _ _)))
    (fun k => by
      have : T.count (fix k) + (y::ₘv::ₘV).count (fix k) ≤ 1 := by
        by_cases hk : k = i
        · subst hk; omega
        · exact hf k hk
      simp only [Multiset.count_cons] at this
      omega)
    (by simp only [Multiset.card_add,Multiset.card_cons] at hn ⊢; omega)
  refine (mul_le_mul h₁ h₂ (h.nonneg _ _) (mul_nonneg (by linarith)
    (weight_nonneg h hL good_assisted _))).trans ?_
  have h₃ := weight_mul (s := s) (T := v::ₘy::ₘ{fix i,fix i}) (R := T+V) h hL fun k => by
    rw [← Multiset.count_add,← hr]
    by_cases hk : k = i
    · subst hk
      right
      simp only [Multiset.count_cons,Multiset.insert_eq_cons,Multiset.count_singleton,
        Multiset.count_add,hy'.symm,hv'.symm,ite_false,ite_true] at hi ⊢
      exact ⟨trivial,by omega⟩
    · left
      have := hf k hk
      simp only [Multiset.count_add,Multiset.count_cons,fix.injEq,hk,ite_false] at this ⊢
      omega
  rw [← hr] at h₃
  have := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ K * base T.card K by positivity)
  exact le_trans (le_of_eq (by ring)) this

theorem exists_double {a : Leg I O} (h : 2 ≤ T.count a) : ∃ R, T = a::ₘa::ₘR := by
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (by omega : 0 < T.count a))
  rw [Multiset.count_cons_self] at h
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (by omega : 0 < R.count a))
  exact ⟨V,rfl⟩

private theorem single_pos (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) (i : I)
    (ht : Table T U) (hs : Within s (T+U))
    (hf : ∀ k ≠ i, T.count (fix k) + U.count (fix k) ≤ 1)
    (hc : (T+U).card ≤ c) (hn : c ≤ n) (hi : 2 ≤ T.count (fix i)) :
    F T U ≤ sole c K * weight assisted A D B w s (T+U) := by
  obtain ⟨T,rfl⟩ := exists_double hi
  refine (extracted h hL hK ht hs (fun k hk => by simpa [Multiset.count_cons,hk] using hf k hk)
    (hc.trans hn)).trans (mul_le_mul_of_nonneg_right ?_ (weight_nonneg h hL good_assisted _))
  simp only [Multiset.card_add,Multiset.card_cons] at hc
  have h₁ : (U.card:ℝ) ≤ c+1 := by exact_mod_cast (by omega : U.card ≤ c+1)
  have h₂ := base_mono hK (by omega : T.card ≤ c)
  have h₃ := (base_pos hK T.card).le
  unfold sole
  gcongr

/-- The estimate of a table with at most one double label. -/
theorem single (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) (i : I)
    (ht : Table T U) (hs : Within s (T+U))
    (hf : ∀ k ≠ i, T.count (fix k) + U.count (fix k) ≤ 1)
    (hc : (T+U).card ≤ c) (hn : c ≤ n) :
    F T U ≤ sole c K * weight assisted A D B w s (T+U) := by
  by_cases h₁ : 2 ≤ T.count (fix i)
  · exact single_pos h hL hK i ht hs hf hc hn h₁
  by_cases h₂ : 2 ≤ U.count (fix i)
  · rw [h.flip,add_comm T U]
    exact single_pos h hL hK i ht.flip (by rwa [add_comm]) (fun k hk => by
      rw [add_comm]; exact hf k hk) (by rwa [add_comm]) hn h₂
  refine (plain h hL hK T U ht hs (fun k => ?_) (hc.trans hn)).trans
    (mul_le_mul_of_nonneg_right ((base_mono hK ?_).trans (base_le_sole hK c))
      (weight_nonneg h hL good_assisted _))
  · by_cases hk : k = i
    · subst hk
      have := ht.sign k
      omega
    · exact hf k hk
  · rw [Multiset.card_add] at hc
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
