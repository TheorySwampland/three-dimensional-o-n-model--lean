module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Local
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Tables of the recursion in large-charge/tensorhardy.md. At each centre the fixed
legs have one sign and the auxiliary legs the opposite one. The weight of a table is a
product over a finite set `s` of centres which contains all its legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]

structure Table (T U : Multiset (Leg I O)) : Prop where
  sign : ∀ i, U.count (fix i) = 0 ∧ T.count (aux i) = 0 ∨
    T.count (fix i) = 0 ∧ U.count (aux i) = 0
  few : ∀ i, T.count (fix i) + U.count (fix i) ≤ 2
  free : ∀ o, T.count (free o) = 0 ∨ U.count (free o) = 0

def Within (s : Finset (I ⊕ O)) (R : Multiset (Leg I O)) : Prop := ∀ y ∈ R, centre y ∈ s

def factor (g : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ) (A D B : I → ℝ) (w : O → ℝ)
    (R : Multiset (Leg I O)) : I ⊕ O → ℝ
  | .inl i => g √(A i) (D i) (B i) (R.count (fix i)) (R.count (aux i))
  | .inr o => w o ^ R.count (free o)

def weight (g : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ) (A D B : I → ℝ) (w : O → ℝ) (s : Finset (I ⊕ O))
    (R : Multiset (Leg I O)) : ℝ := ∏ z ∈ s, factor g A D B w R z

variable {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}
  {T U R P Q R' P' : Multiset (Leg I O)} {g : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ}

omit [DecidableEq I] [DecidableEq O] in
theorem Within.mono (h : Within s R) (hs : P ⊆ R) : Within s P := fun y hy => h y (hs hy)

omit [DecidableEq I] [DecidableEq O] in
theorem Within.add (h : Within s R) (hp : Within s P) : Within s (R+P) := fun y hy =>
  (Multiset.mem_add.mp hy).elim (h y) (hp y)

theorem Table.flip (h : Table T U) : Table U T where
  sign i := by have := h.sign i; omega
  few i := by have := h.few i; omega
  free o := by have := h.free o; omega

theorem Table.mono (h : Table T U) (ht : P ≤ T) (hu : Q ≤ U) : Table P Q where
  sign i := by
    have := h.sign i
    have := Multiset.count_le_of_le (fix i) ht
    have := Multiset.count_le_of_le (aux i) ht
    have := Multiset.count_le_of_le (fix i) hu
    have := Multiset.count_le_of_le (aux i) hu
    omega
  few i := by
    have := h.few i
    have := Multiset.count_le_of_le (fix i) ht
    have := Multiset.count_le_of_le (fix i) hu
    omega
  free o := by
    have := h.free o
    have := Multiset.count_le_of_le (Leg.free o) ht
    have := Multiset.count_le_of_le (Leg.free o) hu
    omega

theorem count_erase (a b : Leg I O) (R : Multiset (Leg I O)) :
    (R.erase b).count a = R.count a - if a = b then 1 else 0 := by
  split_ifs with h
  · rw [h,Multiset.count_erase_self]
  · rw [Multiset.count_erase_of_ne h,Nat.sub_zero]

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weighted.root
    (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (i : I) :
    0 < √(A i) ∧ 0 < D i ∧ D i ≤ √(A i) ∧ 0 ≤ B i := by
  obtain ⟨ha,hd,hb⟩ := h.pos i
  refine ⟨Real.sqrt_pos.mpr ha,hd,Real.le_sqrt_of_sq_le ?_,hb⟩
  exact (le_mul_of_one_le_left (sq_nonneg _) hL).trans (h.small i)

theorem factor_nonneg (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hg : Good g)
    (R : Multiset (Leg I O)) (z : I ⊕ O) : 0 ≤ factor g A D B w R z := by
  cases z with
  | inl i =>
    obtain ⟨hr,hd,hdr,hb⟩ := h.root hL i
    exact (hg _ _ _ hr hd hdr hb).1 _ _
  | inr o => exact pow_nonneg (h.ordinary o) _

theorem weight_nonneg (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hg : Good g)
    (R : Multiset (Leg I O)) : 0 ≤ weight g A D B w s R :=
  Finset.prod_nonneg fun z _ => factor_nonneg h hL hg R z

theorem weight_zero : weight assisted A D B w s 0 = 1 :=
  Finset.prod_eq_one fun z _ => by cases z <;> simp [factor,assisted,ordinary]

theorem prod_mark {ι : Type*} [DecidableEq ι] {t : Finset ι} {c : ι} (hc : c ∈ t) (a : ℝ) :
    ∏ z ∈ t, (if z = c then a else 1) = a :=
  Finset.prod_ite_eq_of_mem' t c (fun _ => a) hc

/-- The cost of one exchange, reduced to the changes at the single centres. -/
theorem weight_exchange (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hg : Good g)
    (hs : ∀ i, Shift (R.count (fix i)) (R.count (aux i)) (R'.count (fix i)) (R'.count (aux i))
      (P'.count (fix i)) (P'.count (aux i)) (P.count (fix i)) (P.count (aux i)))
    (ho : ∀ o, R'.count (free o) + P'.count (free o) = R.count (free o) + P.count (free o)) :
    weight g A D B w s R' * weight assisted A D B w s P' ≤
      weight g A D B w s R * weight assisted A D B w s P := by
  unfold weight
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun z _ => mul_nonneg (factor_nonneg h hL hg _ _)
    (factor_nonneg h hL good_assisted _ _)) fun z _ => ?_
  cases z with
  | inl i =>
    obtain ⟨hr,hd,hdr,hb⟩ := h.root hL i
    exact (hg _ _ _ hr hd hdr hb).2 _ _ _ _ _ _ _ _ (hs i)
  | inr o =>
    simp only [factor]
    rw [← pow_add,← pow_add,ho]

theorem weight_mul (h : Weighted F A D B w n K L) (hL : 1 ≤ L)
    (hc : ∀ i, T.count (fix i) + R.count (fix i) ≤ 1 ∨
      T.count (fix i) = 2 ∧ R.count (fix i) = 0) :
    weight assisted A D B w s T * weight assisted A D B w s R ≤
      weight assisted A D B w s (T+R) := by
  unfold weight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun z _ => mul_nonneg (factor_nonneg h hL good_assisted _ _)
    (factor_nonneg h hL good_assisted _ _)) fun z _ => ?_
  cases z with
  | inl i =>
    obtain ⟨hr,hd,hdr,hb⟩ := h.root hL i
    simp only [factor,Multiset.count_add]
    exact assisted_mul hr hd hdr hb (hc i)
  | inr o => simp only [factor,Multiset.count_add,pow_add]; exact le_rfl

theorem price_weight {a : Leg I O} (ha : centre a ∈ s) :
    price D w a = weight assisted A D B w s {a} := by
  rw [← prod_mark ha (price D w a)]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases z <;> cases a <;>
    simp only [centre,price,factor,Multiset.count_singleton,assisted,ordinary,Sum.inl.injEq,
      Sum.inr.injEq,fix.injEq,aux.injEq,free.injEq,reduceCtorEq] <;>
    split_ifs <;> simp_all

theorem dipole_weight {i : I} (ha : 0 ≤ A i) (hi : .inl i ∈ s) :
    A i = weight assisted A D B w s {fix i,aux i} := by
  rw [← prod_mark hi (A i)]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases z with
  | inl k =>
    by_cases hk : k = i
    · subst hk
      simp [factor,assisted,ordinary,Real.sq_sqrt ha]
    · simp [factor,assisted,ordinary,hk]
  | inr o => simp [factor]

theorem sum_le {ι : Type*} (M : Multiset ι) (f : ι → ℝ) {c : ℝ} (h : ∀ y ∈ M, f y ≤ c) :
    (M.map f).sum ≤ M.card * c := by
  have := Multiset.sum_le_card_nsmul (M.map f) c fun a ha => by
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
    exact h y hy
  simpa using this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
