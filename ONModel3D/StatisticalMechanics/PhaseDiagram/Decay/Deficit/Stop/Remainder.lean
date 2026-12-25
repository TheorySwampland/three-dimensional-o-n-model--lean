module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Rectangle
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The remainder of the exact step as one more term of the divided drift, and the passage of a
divided drift to other rows and columns, positive/insert.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten

section Sandwich

variable {K : ℕ} {R C R' C' : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Fintype R'] [Fintype C'] [DecidableEq R'] [DecidableEq C']

/-- A divided variation between two contractions. -/
theorem splits_sandwich {G : ℕ → Matrix R C ℝ} {P : ℕ → Prop} {c : ℝ} (h : Row.Splits K G P c)
    {A : Matrix R R' ℝ} (hA : top A ≤ 1) {B : Matrix C C' ℝ} (hB : top B ≤ 1) :
    Row.Splits K (fun j => Aᵀ * G j * B) P c := by
  obtain ⟨q,S,hS,time,U,V,h₁,h₂,h₃⟩ := h
  refine ⟨q,S,hS,time,fun a => U a * A,fun a => V a * B,h₁,fun j hj => ?_,
    (sum_le_sum fun a _ => ?_).trans h₃⟩
  · change Aᵀ * G j * B = _
    rw [h₂ j hj,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Row.timed,Row.timed,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · ext x y
      have k₁ : (U a * A) i x = ∑ r, U a i r * A r x := Matrix.mul_apply
      have k₂ : (V a * B) i y = ∑ s, V a i s * B s y := Matrix.mul_apply
      rw [Matrix.mul_apply]
      change _ = (U a * A) i x * (V a * B) i y
      rw [k₁,k₂,sum_mul_sum,sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_apply,sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [vecMulVec_apply,transpose_apply]
      ring
    · rw [Matrix.mul_zero,Matrix.zero_mul]
  · classical
    have k₁ : top (U a * A) ≤ top (U a) :=
      (top_mul_le (U a) A).trans (mul_le_of_le_one_right (top_nonneg _) hA)
    have k₂ : top (V a * B) ≤ top (V a) :=
      (top_mul_le (V a) B).trans (mul_le_of_le_one_right (top_nonneg _) hB)
    have k₃ : norm 4 (U a * A) ≤ norm 4 (U a) :=
      (norm_mul_top_le (by norm_num) (U a) A).trans (mul_le_of_le_one_right (norm_nonneg _ _) hA)
    have k₄ : norm 4 (V a * B) ≤ norm 4 (V a) :=
      (norm_mul_top_le (by norm_num) (V a) B).trans (mul_le_of_le_one_right (norm_nonneg _ _) hB)
    exact min_le_min (mul_le_mul k₁ k₄ (norm_nonneg _ _) (top_nonneg _))
      (mul_le_mul k₃ k₂ (top_nonneg _) (norm_nonneg _ _))

end Sandwich

section Remainder

variable {K : ℕ} {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- Any variation, divided into its steps. -/
theorem splits_steps (G : ℕ → Matrix R C ℝ) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < K) :
    Row.Splits K G (· ∈ J) (∑ j ∈ J, norm 4 (G j)) := by
  let g (a : Fin K) : Matrix R C ℝ := if a.val ∈ J then G a else 0
  refine ⟨K,fun _ => R,fun _ => inferInstance,fun a _ => a.val,fun _ => 1,g,fun a _ => a.isLt,
    fun j hj => ?_,?_⟩
  · have hj' : j ∈ J := hj
    rw [sum_eq_single_of_mem ⟨j,hJ j hj'⟩ (mem_univ _)]
    · ext x y
      rw [Row.timed,Matrix.sum_apply,sum_eq_single_of_mem x (mem_univ x)]
      · simp [vecMulVec_apply,g,hj']
      · intro i _ hi
        simp [vecMulVec_apply,Matrix.one_apply_ne hi]
    · intro a _ ha
      have h₁ : a.val ≠ j := fun h => ha (Fin.ext h)
      simp [Row.timed,h₁]
  · have h₁ : top (1 : Matrix R R ℝ) ≤ 1 := top_le_of_dot zero_le_one fun x => by
      rw [one_mulVec,one_pow,one_mul]
    have h₂ : ∑ a : Fin K, norm 4 (g a) = ∑ j ∈ J, norm 4 (G j) := by
      have h₃ (a : Fin K) : norm 4 (g a) = if a.val ∈ J then norm 4 (G a) else 0 := by
        simp only [g]
        split_ifs
        · rfl
        · exact norm_zero (by norm_num)
      simp only [h₃]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j ∈ J then norm 4 (G j) else 0) K,← sum_filter]
      refine sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
      simp only [mem_filter,mem_range]
      exact ⟨fun h => h.2,fun h => ⟨hJ j h,h⟩⟩
    refine (sum_le_sum fun a _ => (min_le_left _ _).trans ?_).trans_eq h₂
    exact mul_le_of_le_one_left (norm_nonneg _ _) h₁

variable {β : Type} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- The parts of a division have at most all the steps together. -/
theorem sum_part_card (f : ℕ → β) : ∑ b, #(part K f b) ≤ K := by
  classical
  have h₁ : ∑ b, #(part K f b) = #(univ.biUnion fun b => part K f b) :=
    (card_biUnion fun b _ b' _ hb => disjoint_left.mpr fun j hj hj' =>
      hb (((mem_part (K := K) (f := f) (b := b)).mp hj).2.1.symm.trans
        ((mem_part (K := K) (f := f) (b := b')).mp hj').2.1)).symm
  rw [h₁]
  refine (card_le_card fun j hj => ?_).trans_eq (card_range K)
  obtain ⟨b,-,hj⟩ := mem_biUnion.mp hj
  exact mem_range.mpr (mem_part.mp hj).1

omit [Fintype β] [DecidableEq β] in
/-- A part of a division whose labels only join close steps is short. -/
theorem part_card_le {f : ℕ → β} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ i e, i ≤ e → e ≤ K → f i = f e → ((e - i : ℕ) : ℝ) ≤ l) (b : β) :
    (#(part K f b) : ℝ) ≤ l := by
  by_cases h₁ : (part K f b).Nonempty
  · have h₂ := mem_part.mp ((part K f b).min'_mem h₁)
    have h₃ := mem_part.mp ((part K f b).max'_mem h₁)
    set i := (part K f b).min' h₁
    set e := (part K f b).max' h₁
    have h₄ : f (e+1) = f e := not_not.mp h₃.2.2
    have h₅ : i ≤ e := (part K f b).min'_le e ((part K f b).max'_mem h₁)
    have h₆ := h i (e+1) (by omega) h₃.1 (h₂.2.1.trans (h₃.2.1.symm.trans h₄.symm))
    refine le_trans ?_ h₆
    have h₇ : part K f b ⊆ Ico i (e+1) := fun j hj =>
      mem_Ico.mpr ⟨(part K f b).min'_le j hj,Nat.lt_succ_of_le ((part K f b).le_max' j hj)⟩
    have h₈ := card_le_card h₇
    rw [Nat.card_Ico] at h₈
    exact_mod_cast h₈
  · rw [not_nonempty_iff_eq_empty.mp h₁,card_empty,Nat.cast_zero]
    exact hl

/-- A variation with a uniform bound of its steps as a term of the divided drift. -/
def remainderTerm {Ω : Type} [Fintype Ω] (T : Schatten.Tree Ω) {G : ℕ → ℕ} (fixed : ∀ M, ℕ → Fin (G M))
    {θ c₀ γ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 1 ≤ c₀) (hγ : γ ≤ 1)
    (hf : ∀ M, 0 < M → ∀ i e, i ≤ e → e ≤ K → fixed M i = fixed M e → ((e - i : ℕ) : ℝ) ≤ K / M)
    (D : ℕ → Ω → Matrix R C ℝ) {r₀ : ℝ} (hr : 0 ≤ r₀) (hD : ∀ j < K, ∀ ω, norm 4 (D j ω) ≤ r₀) :
    Term T K R C fixed θ c₀ γ where
  drift := D
  clock := fun _ _ => 0
  size := fun _ J => #J * r₀
  full := fun _ => K * r₀
  known := fun k _ => Tree.known_const 0
  clock_nonneg := fun _ _ => le_rfl
  size_nonneg := fun _ J => by positivity
  full_nonneg := fun _ => by positivity
  splits := fun ω J hJ => by
    obtain ⟨q,S,hS,time,U,V,h₁,h₂,h₃⟩ := splits_steps (K := K) (fun j => D j ω) hJ
    refine ⟨q,S,hS,time,U,V,h₁,h₂,h₃.trans ?_⟩
    have k₁ : ∑ j ∈ J, norm 4 (D j ω) ≤ #J * r₀ := by
      refine (sum_le_sum fun j hj => hD j (hJ j hj) ω).trans_eq ?_
      rw [sum_const,nsmul_eq_mul]
    have k₂ : (#J : ℝ) * r₀ ≤ K * r₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hr
      have := card_le_card (fun j hj => mem_range.mpr (hJ j hj) : J ⊆ range K)
      rw [card_range] at this
      exact_mod_cast this
    have k₃ : 0 ≤ (#J : ℝ) * r₀ := by positivity
    have k₄ : (#J : ℝ) * r₀ ≤ ((#J : ℝ) * r₀) ^ (1-θ) * (K * r₀) ^ θ := by
      calc (#J : ℝ) * r₀ = ((#J : ℝ) * r₀) ^ (1-θ) * ((#J : ℝ) * r₀) ^ θ := by
            rw [← Real.rpow_add_of_nonneg k₃ (by linarith) hθ,sub_add_cancel,Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow k₃ k₂ hθ) (by positivity)
    refine k₁.trans (k₄.trans (le_mul_of_one_le_left (by positivity) hc))
  small := fun {M} hM {d} hd ω hω {q} f hfq => by
    have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h₁ (b : Fin q) : (#(part K f b) : ℝ) ≤ K / M := part_card_le (by positivity)
      (fun i e hie he h => hf M hM i e hie he (hfq i e h).2) b
    have h₂ : ∑ b, (#(part K f b) : ℝ) ≤ K := by exact_mod_cast sum_part_card (K := K) f
    have h₃ (b : Fin q) : ((#(part K f b) : ℝ) * r₀) ^ 2 ≤ K / M * r₀^2 * #(part K f b) := by
      have h₄ := mul_le_mul_of_nonneg_right (h₁ b) (by positivity : 0 ≤ r₀^2 * #(part K f b))
      nlinarith
    refine (sum_le_sum fun b _ => h₃ b).trans ?_
    rw [← mul_sum]
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (K:ℝ) / M * r₀^2)
    have h₅ : (K:ℝ) / M * r₀^2 * K = (K * r₀)^2 * (M:ℝ)^(-1:ℝ) := by
      rw [Real.rpow_neg_one]
      ring
    rw [h₅] at h₄
    refine h₄.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hω 2)
      (Real.rpow_le_rpow_of_exponent_le hM' (by linarith)) (by positivity) (by positivity))

end Remainder

section Equal

/-- The division of the steps into equal parts. -/
def equal (K M : ℕ) (i : ℕ) : Fin (M+1) := ⟨min M (i*M/K),Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem equal_fibered (K M : ℕ) : Row.Fibered (equal K M) := fun i j k hij hjk h => by
  have mono {i j : ℕ} (h : i ≤ j) : equal K M i ≤ equal K M j :=
    Fin.mk_le_mk.mpr (min_le_min le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_right M h)))
  exact le_antisymm ((mono hjk).trans h.ge) (mono hij)

theorem equal_close {K M i e : ℕ} (hM : 0 < M) (hie : i ≤ e) (he : e ≤ K)
    (h : equal K M i = equal K M e) : ((e - i : ℕ) : ℝ) ≤ K / M := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have : e - i = 0 := by omega
    rw [this]
    simp
  have bound {j : ℕ} (hj : j ≤ K) : j*M/K ≤ M :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right M hj)
  have h₁ : i*M/K = e*M/K := by
    have h₂ := congrArg Fin.val h
    change min M (i*M/K) = min M (e*M/K) at h₂
    rwa [min_eq_right (bound (hie.trans he)),min_eq_right (bound he)] at h₂
  have h₂ : (e - i) * M < K := by
    have h₃ := Nat.div_add_mod (i*M) K
    have h₄ := Nat.div_add_mod (e*M) K
    have h₅ := Nat.mod_lt (e*M) hK
    rw [h₁] at h₃
    rw [Nat.sub_mul]
    omega
  rw [le_div_iff₀ (by exact_mod_cast hM)]
  exact_mod_cast h₂.le

/-- The common refinement of a division with the equal parts. -/
def refined {G : ℕ → ℕ} (fixed : ∀ M, ℕ → Fin (G M)) (K M : ℕ) (i : ℕ) : Fin (G M * (M+1)) :=
  finProdFinEquiv (fixed M i,equal K M i)

theorem refined_eq {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {K M i e : ℕ}
    (h : refined fixed K M i = refined fixed K M e) : fixed M i = fixed M e ∧ equal K M i = equal K M e :=
  Prod.mk.inj (finProdFinEquiv.injective h)

theorem refined_fibered {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} (h : ∀ M, Row.Fibered (fixed M))
    (K M : ℕ) : Row.Fibered (refined fixed K M) := fun i j k hij hjk hik => by
  obtain ⟨h₁,h₂⟩ := refined_eq hik
  rw [refined,refined,h M i j k hij hjk h₁,equal_fibered K M i j k hij hjk h₂]

end Equal

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
