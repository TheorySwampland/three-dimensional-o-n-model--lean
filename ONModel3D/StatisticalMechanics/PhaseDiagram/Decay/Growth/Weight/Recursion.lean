module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Pair

/-! The leg weights of large-charge/tensorhardy.md, 从标签交换到逐腿权. By exchanges the
number of double labels decreases, and every double label of the first table keeps one
lonely leg. The constants depend only on the number of labels and on `K`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open Leg Weight

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}
  {T U : Multiset (Leg I O)}

theorem Weight.need_mono (hK : 1 ≤ K) {b c : ℕ} (h : b ≤ c) : need b K ≤ need c K := by
  have h₁ := base_mono hK h
  have h₂ := base_pos hK b
  have h₃ : (2*K)^b ≤ (2*K)^c := pow_le_pow_right₀ (by linarith) h
  have h₄ : (b:ℝ) ≤ c := by exact_mod_cast h
  unfold need
  gcongr

theorem Weight.couple_nonneg (hK : 1 ≤ K) (c : ℕ) : 0 ≤ couple c K := by
  have := one_le_sole hK (c+2)
  unfold couple turn
  positivity

/-- The constant of one step of the recursion for tables of at most `c` legs. -/
def Weight.rate (c : ℕ) (K : ℝ) : ℝ := turn c K * couple (c+2) K

/-- One step for a positive double label at `i`, if the first output is estimated. -/
theorem Weight.advance (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hN : need (c+2) K ≤ L) (hn : 4*c+10 ≤ n) {i : I} (ht : Table T U) (hs : Within s (T+U))
    (hc : (T+U).card ≤ c) (hi : 2 ≤ T.count (fix i)) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ T' U', Table T' U' → Within s (T'+U') → (T'+U').card ≤ c →
      (T'+U').countP (fun a => fixed a = true) < (T+U).countP (fun a => fixed a = true) →
      F T' U' ≤ C * weight improved A D B w s (T'+U')) :
    F T U ≤ rate c K * C * weight improved A D B w s (T+U) := by
  obtain ⟨J,R,V,st,rfl,rfl⟩ := exists_stage s ht hs hi
  refine (step h hL hK ((need_mono hK (by omega)).trans hN) (by omega) good_improved st hs hc hC
    (couple_nonneg hK (c+2)) fun T' U' P' Q' m => ⟨?_,?_⟩).trans_eq (by unfold rate; ring)
  · exact hr T' U' (m.first st) (m.within hs).1 ((m.card st).1.trans hc) m.fixed
  · have key (j : I) (hj : ∀ k ≠ j, Q'.count (fix k) ≤ 1) :=
      pair h hL hK hN (by omega) i j (m.second st) (m.within hs).2
        ((m.card st).2.trans (Nat.add_le_add_right hc 2))
        (fun k hk => (m.count_second hk).le.trans (by omega)) hj
    have hf (k : I) := (count_fix (O := O) J k).1
    cases m with
    | take y hy =>
      cases y with
      | fix j =>
        refine key j fun k hk => ?_
        simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,hf,
          fix.injEq,hk,reduceCtorEq,ite_false]
        split_ifs <;> omega
      | aux j =>
        refine key i fun k _ => ?_
        simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,hf,
          reduceCtorEq,ite_false]
        split_ifs <;> omega
      | free o =>
        refine key i fun k _ => ?_
        simp only [Multiset.count_add,Multiset.count_cons,Multiset.count_singleton,hf,
          reduceCtorEq,ite_false]
        split_ifs <;> omega
    | back j hj =>
      refine key i fun k _ => ?_
      simp only [Multiset.count_add,Multiset.count_singleton,hf,reduceCtorEq,ite_false]
      split_ifs <;> omega

/-- The recursion over the number of fixed legs, with explicit constants. -/
theorem Weight.recursion (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hN : need (c+2) K ≤ L) (hn : 4*c+10 ≤ n) (k : ℕ) (T U : Multiset (Leg I O))
    (ht : Table T U) (hs : Within s (T+U)) (hc : (T+U).card ≤ c)
    (hk : (T+U).countP (fun a => fixed a = true) < k) :
    F T U ≤ rate c K ^ k * base c K * weight improved A D B w s (T+U) := by
  have hb := base_pos hK c
  have h₁ : 1 ≤ rate c K := by
    have h₂ (c : ℕ) : 1 ≤ turn c K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (one_le_mul_of_one_le_of_one_le hK (by have : (0:ℝ) ≤ c := c.cast_nonneg
                                             linarith))
    have h₃ := one_le_sole hK (c+2+2)
    exact one_le_mul_of_one_le_of_one_le (h₂ c) (one_le_mul_of_one_le_of_one_le (h₂ (c+2))
      (one_le_mul_of_one_le_of_one_le h₃ (one_le_mul_of_one_le_of_one_le hK h₃)))
  induction k generalizing T U with
  | zero => omega
  | succ k ih =>
    have hC : 0 ≤ rate c K ^ k * base c K := by positivity
    have he : rate c K ^ (k+1) * base c K = rate c K * (rate c K ^ k * base c K) := by ring
    rw [he]
    by_cases hT : ∃ i, 2 ≤ T.count (fix i)
    · obtain ⟨i,hi⟩ := hT
      exact advance h hL hK hN hn ht hs hc hi hC fun T' U' a b d e => ih T' U' a b d (by omega)
    by_cases hU : ∃ i, 2 ≤ U.count (fix i)
    · obtain ⟨i,hi⟩ := hU
      rw [h.flip]
      rw [add_comm T U] at hs hc hk ⊢
      exact advance h hL hK hN hn ht.flip hs hc hi hC
        fun T' U' a b d e => ih T' U' a b d (by omega)
    have hf (i : I) : T.count (fix i) + U.count (fix i) ≤ 1 := by
      have := ht.sign i
      have := not_exists.mp hT i
      have := not_exists.mp hU i
      omega
    have hw : weight improved A D B w s (T+U) = weight assisted A D B w s (T+U) := by
      refine Finset.prod_congr rfl fun z _ => ?_
      cases z with
      | inl i =>
        have := hf i
        rw [factor,factor,improved,ite_eq_right]
        rw [Multiset.count_add]
        omega
      | inr o => rfl
    rw [hw]
    refine (plain h hL hK T U ht hs hf (by omega)).trans (mul_le_mul_of_nonneg_right ?_
      (weight_nonneg h hL good_assisted _))
    refine (base_mono hK (by rw [Multiset.card_add] at hc; omega : T.card ≤ c)).trans ?_
    rw [← he]
    exact le_mul_of_one_le_left hb.le (one_le_pow₀ h₁)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
