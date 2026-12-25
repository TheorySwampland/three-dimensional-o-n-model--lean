module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Recursion

/-! The bound by leg weights for double labels at `X` and `Y` and ordinary labels at `P`
and `M`, large-charge/tensorhardy.md (2) before the choice of the auxiliary distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open Leg Weight

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ}

/-- Double labels at `X` and ordinary labels at `P`, all of one sign. -/
def Weight.initial (X : Finset I) (P : Finset O) : Multiset (Leg I O) :=
  X.val.map fix+X.val.map fix+P.val.map free

theorem Weight.initial_fix (X : Finset I) (P : Finset O) (i : I) :
    (initial X P).count (fix i) = (if i ∈ X then 2 else 0) ∧
    (initial X P).count (aux i) = 0 := by
  have h₁ : (P.val.map (free (I := I))).count (fix i) = 0 :=
    Multiset.count_eq_zero.mpr (by simp)
  have h₂ : (P.val.map (free (I := I))).count (aux i) = 0 :=
    Multiset.count_eq_zero.mpr (by simp)
  obtain ⟨c₁,c₂,-,-⟩ := count_fix (O := O) X i
  simp only [initial,Multiset.count_add,h₁,h₂,c₁,c₂]
  refine ⟨?_,trivial⟩
  split_ifs <;> rfl

theorem Weight.initial_free (X : Finset I) (P : Finset O) (o : O) :
    (initial X P).count (free o) = (if o ∈ P then 1 else 0) := by
  have h : (P.val.map (free (I := I))).count (free o) = (if o ∈ P then 1 else 0) := by
    rw [Multiset.count_map_eq_count' _ _ (fun a b e => by simpa using e),
      Multiset.count_eq_of_nodup P.nodup]
    rfl
  simp only [initial,Multiset.count_add,h,(count_fix_free X o).1,Nat.zero_add]

theorem Weight.initial_weight (X Y : Finset I) (P M : Finset O) (hX : Disjoint X Y)
    (hP : Disjoint P M) :
    weight improved A D B w ((X ∪ Y).disjSum (P ∪ M)) (initial X P+initial Y M) =
      (∏ i ∈ X ∪ Y, B i * D i / √(A i)) * ∏ o ∈ P ∪ M, w o := by
  rw [weight,Finset.prod_disjSum]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := initial_fix X P i
    obtain ⟨h₃,h₄⟩ := initial_fix Y M i
    have h₅ : (initial X P+initial Y M).count (fix i) = 2 := by
      rw [Multiset.count_add,h₁,h₃]
      rcases Finset.mem_union.mp hi with hi | hi
      · simp [hi,Finset.disjoint_left.mp hX hi]
      · simp [hi,Finset.disjoint_right.mp hX hi]
    have h₆ : (initial X P+initial Y M).count (aux i) = 0 := by
      rw [Multiset.count_add,h₂,h₄]
    simp [factor,improved,h₅,h₆]
  · refine Finset.prod_congr rfl fun o ho => ?_
    have h : (initial X P+initial Y M).count (free o) = 1 := by
      rw [Multiset.count_add,initial_free,initial_free]
      rcases Finset.mem_union.mp ho with ho | ho
      · simp [ho,Finset.disjoint_left.mp hP ho]
      · simp [ho,Finset.disjoint_right.mp hP ho]
    simp [factor,h]

/-- The bound with explicit constants for tables of at most `c` legs. -/
theorem Weighted.bound (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hN : need (c+2) K ≤ L) (hn : 4*c+10 ≤ n) (X Y : Finset I) (P M : Finset O)
    (hX : Disjoint X Y) (hP : Disjoint P M) (hc : 2*X.card+2*Y.card+P.card+M.card ≤ c) :
    F (X.val.map fix+X.val.map fix+P.val.map free) (Y.val.map fix+Y.val.map fix+M.val.map free) ≤
      rate c K ^ (c+1) * base c K *
        (∏ i ∈ X ∪ Y, B i * D i / √(A i)) * ∏ o ∈ P ∪ M, w o := by
  rw [mul_assoc,← initial_weight X Y P M hX hP]
  have hs : (initial X P+initial Y M : Multiset (Leg I O)).card ≤ c := by
    simp only [initial,Multiset.card_add,Multiset.card_map,Finset.card_val]
    omega
  refine recursion h hL hK hN hn (c+1) (initial X P) (initial Y M) ⟨?_,?_,?_⟩ ?_ hs
    (Nat.lt_succ_of_le ((Multiset.countP_le_card _ _).trans hs))
  · intro i
    obtain ⟨h₁,h₂⟩ := initial_fix X P i
    obtain ⟨h₃,h₄⟩ := initial_fix Y M i
    by_cases hi : i ∈ X
    · exact .inl ⟨by rw [h₃,ite_eq_right (Finset.disjoint_left.mp hX hi)],h₂⟩
    · exact .inr ⟨by rw [h₁,ite_eq_right hi],h₄⟩
  · intro i
    rw [(initial_fix X P i).1,(initial_fix Y M i).1]
    by_cases hi : i ∈ X
    · simp [hi,Finset.disjoint_left.mp hX hi]
    · rw [ite_eq_right hi]
      split_ifs <;> omega
  · intro o
    rw [initial_free,initial_free]
    by_cases ho : o ∈ P
    · exact .inr (ite_eq_right (Finset.disjoint_left.mp hP ho))
    · exact .inl (ite_eq_right ho)
  · intro y hy
    cases y with
    | fix i =>
      have := Multiset.count_pos.mpr hy
      rw [Multiset.count_add,(initial_fix X P i).1,(initial_fix Y M i).1] at this
      simp only [centre,Finset.inl_mem_disjSum,Finset.mem_union]
      by_contra hi
      rw [not_or] at hi
      simp [hi.1,hi.2] at this
    | aux i =>
      have := Multiset.count_pos.mpr hy
      simp [(initial_fix X P i).2,(initial_fix Y M i).2] at this
    | free o =>
      have := Multiset.count_pos.mpr hy
      rw [Multiset.count_add,initial_free,initial_free] at this
      simp only [centre,Finset.inr_mem_disjSum,Finset.mem_union]
      by_contra ho
      rw [not_or] at ho
      simp [ho.1,ho.2] at this

/-- Every double label costs `B i * D i / √(A i)` and every ordinary label its weight. -/
theorem leg_weight (n : ℕ) : ∃ m : ℕ, ∀ K : ℝ, ∃ L C : ℝ, 0 < L ∧ 0 < C ∧
    ∀ (I : Type u) (O : Type v) [DecidableEq I] [DecidableEq O]
      (F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ) (A D B : I → ℝ) (w : O → ℝ),
      Weighted F A D B w m K L → ∀ (X Y : Finset I) (P M : Finset O), Disjoint X Y → Disjoint P M →
      X.card+Y.card+P.card+M.card ≤ n →
      F (X.val.map fix+X.val.map fix+P.val.map free)
          (Y.val.map fix+Y.val.map fix+M.val.map free) ≤
        C * (∏ i ∈ X ∪ Y, B i * D i / √(A i)) * ∏ o ∈ P ∪ M, w o := by
  refine ⟨4*(2*n)+10,fun K => ?_⟩
  have hK : 1 ≤ max K 1 := le_max_right _ _
  have h₁ := base_pos hK (2*n)
  have h₂ : 0 < rate (2*n) (max K 1) := by
    have := one_le_sole hK (2*n+2+2)
    unfold rate couple turn
    positivity
  refine ⟨max (need (2*n+2) (max K 1)) 1,rate (2*n) (max K 1) ^ (2*n+1) * base (2*n) (max K 1),
    lt_of_lt_of_le one_pos (le_max_right _ _),by positivity,?_⟩
  intro I O _ _ F A D B w h X Y P M hX hP hc
  exact (h.relax le_rfl (le_max_left K 1) le_rfl).bound (le_max_right _ _) hK (le_max_left _ _)
    le_rfl X Y P M hX hP (by omega)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
