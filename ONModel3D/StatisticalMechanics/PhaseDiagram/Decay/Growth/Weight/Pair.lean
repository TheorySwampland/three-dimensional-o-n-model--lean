module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Single
import Mathlib.Tactic.Abel

/-! At most two double labels of opposite sign, large-charge/tensorhardy.md,
从标签交换到逐腿权. The auxiliary table of one exchange is the mirrored pair (9) or has
a single double label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}
  {T U : Multiset (Leg I O)} {i j : I} {J : Finset I}

/-- The constant for tables of at most `c` legs with two double labels. -/
def couple (c : ℕ) (K : ℝ) : ℝ := turn c K * (sole (c+2) K * (K * sole (c+2) K))

theorem one_le_sole (hK : 1 ≤ K) (c : ℕ) : 1 ≤ sole c K := by
  have : 1 ≤ base 0 K := by simp [base]
  exact this.trans ((base_mono hK (Nat.zero_le c)).trans (base_le_sole hK c))

/-- A positive double label at `i` and all negative double labels, one leg of each apart. -/
theorem exists_stage (s : Finset (I ⊕ O)) (ht : Table T U) (hs : Within s (T+U))
    (hi : 2 ≤ T.count (fix i)) :
    ∃ J R V, Stage i J R V ∧ T = fix i::ₘfix i::ₘR ∧ U = J.val.map fix+V := by
  obtain ⟨R,rfl⟩ := exists_double hi
  let J := s.toLeft.filter fun k => U.count (fix k) = 2
  have hJ (k : I) : k ∈ J ↔ U.count (fix k) = 2 := by
    simp only [J,Finset.mem_filter,Finset.mem_toLeft,and_iff_right_iff_imp]
    intro hk
    exact hs (fix k) (Multiset.mem_add.mpr (.inr (Multiset.count_pos.mp (by omega))))
  have hle : J.val.map fix ≤ U := Multiset.le_iff_count.mpr fun a => by
    cases a with
    | fix k =>
      rw [(count_fix J k).1]
      split_ifs with hk
      · have := (hJ k).mp hk
        omega
      · exact Nat.zero_le _
    | aux k => rw [(count_fix J k).2.1]; exact Nat.zero_le _
    | free o => rw [(count_fix_free J o).1]; exact Nat.zero_le _
  have he : U = J.val.map fix+(U-J.val.map fix) := (add_tsub_cancel_of_le hle).symm
  exact ⟨J,R,U-J.val.map fix,⟨he ▸ ht,fun k => by rw [← he]; exact hJ k⟩,rfl,he⟩

/-- The mirrored pair has the weight in (9). -/
theorem mirror_le (h : Weighted F A D B w n K L) (hK : 1 ≤ K) (hij : i ≠ j)
    (hi : .inl i ∈ s) (hj : .inl j ∈ s) :
    F {fix i,fix i,aux j} {aux i,fix j,fix j} ≤
      K * weight assisted A D B w s ({fix i,fix i,aux j}+{aux i,fix j,fix j}) := by
  refine (h.mirror i j hij).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by linarith))
  rw [Real.sqrt_mul (h.pos i).1.le,
    show B i * B j * (√(A i) * √(A j)) = (B i * √(A i)) * (B j * √(A j)) by ring,
    ← prod_mark hi (B i * √(A i)),← prod_mark hj (B j * √(A j)),← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases z with
  | inl k =>
    by_cases hk : k = i
    · subst hk
      simp [factor,assisted,hij]
    · by_cases hk' : k = j
      · subst hk'
        simp [factor,assisted,hk]
      · simp [factor,assisted,ordinary,hk,hk']
  | inr o => simp [factor]

/-- The estimate with at most one positive and one negative double label. -/
theorem pair (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) (hN : need c K ≤ L)
    (hc : 4*c+2 ≤ n) (i j : I) (ht : Table T U) (hs : Within s (T+U)) (hn : (T+U).card ≤ c)
    (hT : ∀ k ≠ i, T.count (fix k) ≤ 1) (hU : ∀ k ≠ j, U.count (fix k) ≤ 1) :
    F T U ≤ couple c K * weight assisted A D B w s (T+U) := by
  have h₁ := one_le_sole hK (c+2)
  have h₂ : 1 ≤ turn c K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_mul_of_one_le_of_one_le hK (by have : (0:ℝ) ≤ c := c.cast_nonneg
                                           linarith))
  have h₃ : 1 ≤ K * sole (c+2) K := one_le_mul_of_one_le_of_one_le hK h₁
  have hle : sole (c+2) K ≤ couple c K :=
    (le_mul_of_one_le_right (by linarith) h₃).trans (le_mul_of_one_le_left (by positivity) h₂)
  have hz := weight_nonneg (s := s) h hL good_assisted (T+U)
  by_cases hi : 2 ≤ T.count (fix i)
  swap
  · refine (single h hL hK j ht hs (fun k hk => ?_) (hn.trans (by omega : c ≤ c+2))
      (by omega)).trans (mul_le_mul_of_nonneg_right hle hz)
    have := ht.sign k
    have := hU k hk
    by_cases hk : k = i
    · subst hk; omega
    · have := hT k hk; omega
  by_cases hj : 2 ≤ U.count (fix j)
  swap
  · refine (single h hL hK i ht hs (fun k hk => ?_) (hn.trans (by omega : c ≤ c+2))
      (by omega)).trans (mul_le_mul_of_nonneg_right hle hz)
    have := ht.sign k
    have := hT k hk
    by_cases hk : k = j
    · subst hk; omega
    · have := hU k hk; omega
  obtain ⟨J,R,V,st,rfl,rfl⟩ := exists_stage s ht hs hi
  have hJ (k) (hk : k ∈ J) : k = j := by
    by_contra e
    have := (st.twice k).mp hk
    have := hU k e
    omega
  refine step h hL hK hN (by omega) good_assisted st hs hn (by linarith) (by linarith)
    fun T' U' P' Q' m => ⟨?_,?_⟩
  · refine single h hL hK j (m.first st) (m.within hs).1 (fun k hk => ?_)
      ((m.card st).1.trans (hn.trans (by omega))) (by omega)
    have h₄ := m.count_first k
    have h₅ := ht.sign k
    have h₆ := hU k hk
    have h₇ := ht.few k
    by_cases hk : k = i
    · rw [ite_eq_left hk] at h₄
      omega
    · have := hT k hk
      omega
  · have hw := weight_nonneg (s := s) h hL good_assisted (P'+Q')
    have hQ (hq : ∀ k ≠ i, Q'.count (fix k) ≤ 1) :
        F P' Q' ≤ K * sole (c+2) K * weight assisted A D B w s (P'+Q') := by
      refine (single h hL hK i (m.second st) (m.within hs).2 (fun k hk => ?_)
        ((m.card st).2.trans (Nat.add_le_add_right hn 2)) (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hK) hw)
      rw [m.count_second hk,Nat.zero_add]
      exact hq k hk
    cases m with
    | take y hy =>
      by_cases he : y = fix j
      · subst he
        have hj' : j ∈ J := (st.twice j).mpr (le_antisymm (by have := ht.few j; omega) hj)
        obtain rfl : J = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj',hJ⟩
        have hij : i ≠ j := fun e => by
          have := ht.sign j
          subst e
          omega
        have hm := mirror_le (s := s) h hK hij (hs (fix i) (by simp)) (hs (fix j) (by simp))
        have hq : ({j} : Finset I).val.map fix+fix j::ₘ{aux i} =
            ({aux i,fix j,fix j} : Multiset (Leg I O)) := by
          simp only [Finset.singleton_val,Multiset.map_singleton,Multiset.insert_eq_cons,
            ← Multiset.singleton_add]
          abel
        rw [hq] at hw ⊢
        exact hm.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) h₁) hw)
      · refine hQ fun k hk => ?_
        have h₄ := (count_fix (O := O) J k).1
        have h₅ : k ∈ J → fix k ≠ y := fun hk e => he (hJ k hk ▸ e.symm)
        simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,h₄,
          reduceCtorEq,ite_false]
        by_cases hk : k ∈ J
        · simp only [hk,h₅ hk,ite_true,ite_false]
          omega
        · simp only [hk,ite_false]
          split_ifs <;> omega
    | back l hl =>
      refine hQ fun k hk => ?_
      have h₄ := (count_fix (O := O) J k).1
      simp only [Multiset.count_add,Multiset.count_singleton,h₄,reduceCtorEq,ite_false]
      split_ifs <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
