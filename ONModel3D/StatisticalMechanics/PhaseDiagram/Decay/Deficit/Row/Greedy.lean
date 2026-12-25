module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Small

/-! The successive segments of times on which the deduction has a small cost up to the
last step. They are known in advance and their number is bounded by the whole cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (norm_nonneg norm_zero)

variable {R C Λ : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {K : ℕ} {G G' : ℕ → Matrix R C ℝ} {η c : ℝ}


theorem Factors.mono {P P' : ℕ → Prop} (h : Factors K G P c) (hP : ∀ j, P' j → P j) :
    Factors K G P' c := by
  obtain ⟨T,i,time,U,V,h1,h2,h3⟩ := h
  exact ⟨T,i,time,U,V,h1,fun j hj => h2 j (hP j hj),h3⟩

theorem Factors.congr {P : ℕ → Prop} (h : ∀ j, P j → G j = G' j) :
    Factors K G P c ↔ Factors K G' P c := by
  constructor <;> rintro ⟨T,i,time,U,V,h1,h2,h3⟩
  · exact ⟨T,i,time,U,V,h1,fun j hj => (h j hj).symm.trans (h2 j hj),h3⟩
  · exact ⟨T,i,time,U,V,h1,fun j hj => (h j hj).trans (h2 j hj),h3⟩

theorem Factors.empty (hη : 0 ≤ η) {P : ℕ → Prop} (hP : ∀ j, ¬ P j) : Factors K G P η := by
  refine ⟨Empty, inferInstance, fun i => i.elim, 0, 0, fun i => i.elim, fun j hj => (hP j hj).elim, ?_⟩
  rw [norm_zero (by norm_num), zero_mul]; exact hη

open scoped Classical in
/-- The first step of the segment of the step `j`. -/
def origin (K : ℕ) (G : ℕ → Matrix R C ℝ) (η : ℝ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if Factors K G (fun i => origin K G η j ≤ i ∧ i < j+1) η then origin K G η j else j+1

theorem origin_succ (j : ℕ) : origin K G η (j+1) = origin K G η j ∧
    Factors K G (fun i => origin K G η j ≤ i ∧ i < j+1) η ∨ origin K G η (j+1) = j+1 ∧
      ¬ Factors K G (fun i => origin K G η j ≤ i ∧ i < j+1) η := by
  rw [origin]
  split_ifs with h
  · exact .inl ⟨rfl,h⟩
  · exact .inr ⟨rfl,h⟩

theorem origin_congr {j : ℕ} (h : ∀ i < j, G i = G' i) : origin K G η j = origin K G' η j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [origin, origin, ih fun i hi => h i (by omega)]
    have : Factors K G (fun i => origin K G' η j ≤ i ∧ i < j+1) η ↔
        Factors K G' (fun i => origin K G' η j ≤ i ∧ i < j+1) η :=
      Factors.congr fun i hi => h i hi.2
    by_cases h1 : Factors K G' (fun i => origin K G' η j ≤ i ∧ i < j+1) η
    · rw [ite_eq_left h1, ite_eq_left (this.mpr h1)]
    · rw [ite_eq_right h1, ite_eq_right fun h' => h1 (this.mp h')]

theorem origin_le (j : ℕ) : origin K G η j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => obtain h | h := origin_succ (K := K) (G := G) (η := η) j <;> omega

theorem origin_mono : Monotone (origin K G η) := monotone_nat_of_le_succ fun j => by
  have := origin_le (K := K) (G := G) (η := η) j
  obtain h | h := origin_succ (K := K) (G := G) (η := η) j <;> omega

theorem origin_idem (j : ℕ) : origin K G η (origin K G η j) = origin K G η j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain h | h := origin_succ (K := K) (G := G) (η := η) j
    · rw [h.1, ih]
    · conv_lhs => rw [h.1]

/-- Without its last step a segment has a small cost. -/
theorem origin_cheap (hη : 0 ≤ η) (a : ℕ) :
    Factors K G (fun j => j < K ∧ origin K G η j = a ∧ origin K G η (j+1) = a) η := by
  classical
  by_cases h : ∃ j, j < K ∧ origin K G η j = a ∧ origin K G η (j+1) = a
  · let s : Finset ℕ := {j ∈ range K | origin K G η j = a ∧ origin K G η (j+1) = a}
    have hs : s.Nonempty := by
      obtain ⟨j,hj,h⟩ := h
      exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, h⟩⟩
    have h1 := (mem_filter.mp (s.max'_mem hs)).2
    have h2 := origin_le (K := K) (G := G) (η := η) (s.max' hs)
    obtain h3 | h3 := origin_succ (K := K) (G := G) (η := η) (s.max' hs)
    · refine h3.2.mono fun j hj => ⟨?_, ?_⟩
      · rw [h1.1, ← hj.2.1]; exact origin_le j
      · exact Nat.lt_succ_of_le (s.le_max' j (mem_filter.mpr ⟨mem_range.mpr hj.1, hj.2⟩))
    · omega
  · exact Factors.empty hη fun j hj => h ⟨j,hj⟩

/-- The number of the segments. -/
theorem card_origin (hη : 0 < η) (hG : Factors K G (fun j => j < K) c) :
    (#((range K).image (origin K G η)) : ℝ) ≤ (c/η)^7 + 1 := by
  classical
  obtain ⟨T,_,time,U,V,ht,hG,hUV⟩ := hG
  let o := origin K G η
  let seg : T → Fin (K+1) := fun i => ⟨o (time i), (origin_le _).trans_lt ((ht i).trans K.lt_succ_self)⟩
  let v := Schatten.norm 8 V
  have hv : 0 ≤ v := norm_nonneg _ _
  let ν : Fin (K+1) → ℝ := fun a => Schatten.norm 7 (rows seg U a)
  have hν (a) : 0 ≤ ν a := norm_nonneg _ _
  let s : Finset (Fin (K+1)) := {a | a.val ∈ (range K).image o ∧ a.val ≠ o (K-1)}
  -- a finished segment is expensive
  have h1 (a : Fin (K+1)) (ha : a ∈ s) : η < ν a * v := by
    by_contra! h
    obtain ⟨h2,h3⟩ := (mem_filter.mp ha).2
    let w : Finset ℕ := {j ∈ range K | o j = a.val}
    have hw : w.Nonempty := by
      obtain ⟨j,hj,hj'⟩ := mem_image.mp h2
      exact ⟨j, mem_filter.mpr ⟨hj,hj'⟩⟩
    set m := w.max' hw
    obtain ⟨h4,h5⟩ := mem_filter.mp (w.max'_mem hw)
    have h4 : m < K := mem_range.mp h4
    have h5 : o m = a.val := h5
    have h6 : m + 1 < K := by
      by_contra h7
      have : m = K-1 := by omega
      exact h3 (by rw [← h5, this])
    obtain h7 | h7 := origin_succ (K := K) (G := G) (η := η) m
    · have : m+1 ∈ w := mem_filter.mpr ⟨mem_range.mpr h6, h7.1.trans h5⟩
      have : m+1 ≤ m := w.le_max' _ this
      omega
    · refine h7.2 ⟨T, inferInstance, time, rows seg U a, V, ht, fun j hj => ?_, h⟩
      have h8 : o j = a.val := by
        refine le_antisymm ((origin_mono (Nat.le_of_lt_succ hj.2)).trans h5.le) ?_
        have h9 := origin_mono (K := K) (G := G) (η := η) hj.1
        rw [origin_idem] at h9
        exact h5.symm.le.trans h9
      rw [hG j (by omega), timed, timed]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h9
      · have h10 : rows seg U a i = U i := by
          simp only [rows]
          exact ite_eq_left (Fin.ext (by simp only [seg, h9, h8]))
        rw [h10]
      · rfl
  have h2 : (#s : ℝ) * η^7 ≤ c^7 := by
    have h3 := sum_rows_le (p := 7) (by norm_num) seg U
    have h4 (x : ℝ) : x ^ (7:ℝ) = x^7 := by exact_mod_cast Real.rpow_natCast x 7
    simp only [h4] at h3
    calc (#s : ℝ) * η^7 ≤ ∑ a ∈ s, (ν a * v)^7 := by
          rw [← nsmul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun a ha => pow_le_pow_left₀ hη.le (h1 a ha).le 7
      _ ≤ ∑ a, (ν a * v)^7 := sum_le_univ_sum_of_nonneg fun a => by
          have := hν a; positivity
      _ = (∑ a, ν a ^ 7) * v^7 := by simp only [mul_pow, sum_mul]
      _ ≤ Schatten.norm 7 U ^ 7 * v^7 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Schatten.norm 7 U * v)^7 := (mul_pow _ _ _).symm
      _ ≤ c^7 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _ _) hv) hUV 7
  have h3 : #((range K).image o) ≤ #s + 1 := by
    have h4 : (range K).image o ⊆ insert (o (K-1)) (s.image Fin.val) := fun a ha => by
      by_cases h5 : a = o (K-1)
      · exact mem_insert.mpr (.inl h5)
      · obtain ⟨j,hj,hj'⟩ := mem_image.mp ha
        have h6 : a < K+1 := by
          rw [← hj']
          exact (origin_le j).trans_lt ((mem_range.mp hj).trans K.lt_succ_self)
        exact mem_insert.mpr (.inr (mem_image.mpr ⟨⟨a,h6⟩, mem_filter.mpr ⟨mem_univ _,ha,h5⟩, rfl⟩))
    exact (card_le_card h4).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
  have h4 : (#s : ℝ) ≤ (c/η)^7 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact h2
  have h5 : (#((range K).image o) : ℝ) ≤ #s + 1 := by exact_mod_cast h3
  linarith

/-- The segment as a label. -/
def segment (K : ℕ) (G : ℕ → Matrix R C ℝ) (η : ℝ) (j : ℕ) : Fin (K+1) :=
  ⟨min (origin K G η j) K, by omega⟩

theorem segment_eq {j : ℕ} (hj : j ≤ K) : (segment K G η j).val = origin K G η j :=
  min_eq_left ((origin_le j).trans hj)

omit [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] in
theorem fibered_of_monotone {Λ' : Type} [PartialOrder Λ'] {f : ℕ → Λ'} (hf : Monotone f) :
    Fibered f := fun _ _ _ h1 h2 h => le_antisymm ((hf h2).trans h.symm.le) (hf h1)

omit [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] in
theorem Fibered.prod {Λ' : Type} {f : ℕ → Λ} {g : ℕ → Λ'} (hf : Fibered f) (hg : Fibered g) :
    Fibered fun j => (f j, g j) := fun i j k h1 h2 h =>
  Prod.ext (hf i j k h1 h2 (congrArg Prod.fst h)) (hg i j k h1 h2 (congrArg Prod.snd h))

theorem segment_mono : Monotone (segment K G η) := fun _ _ h =>
  Fin.mk_le_mk.mpr (min_le_min_right K (origin_mono h))

theorem segment_cheap (hη : 0 ≤ η) (f : ℕ → Λ) (a : Fin (K+1)) :
    Factors K G (fun j => j < K ∧ segment K G η j = a ∧
      ¬ Stop (fun j => (f j, segment K G η j)) j) η := by
  refine (origin_cheap hη a.val).mono fun j hj => ⟨hj.1, ?_, ?_⟩
  · rw [← segment_eq hj.1.le, hj.2.1]
  · have h1 : segment K G η (j+1) = segment K G η j :=
      congrArg Prod.snd (not_not.mp hj.2.2)
    rw [← segment_eq (Nat.succ_le_of_lt hj.1), h1, hj.2.1]

theorem card_segment [Fintype Λ] [DecidableEq Λ] (hη : 0 < η) (hG : Factors K G (fun j => j < K) c)
    (f : ℕ → Λ) : (#((range K).image fun j => (f j, segment K G η j)) : ℝ) ≤
      Fintype.card Λ * ((c/η)^7 + 1) := by
  have h1 : (range K).image (fun j => (f j, segment K G η j)) ⊆
      univ ×ˢ (range K).image (segment K G η) := fun p hp => by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _, mem_image_of_mem _ hj⟩
  have h2 : #((range K).image (segment K G η)) = #((range K).image (origin K G η)) := by
    have h3 : ((range K).image (segment K G η)).image Fin.val = (range K).image (origin K G η) := by
      rw [image_image]
      exact image_congr fun j hj => segment_eq (mem_range.mp hj).le
    rw [← h3, card_image_of_injective _ Fin.val_injective]
  have h3 := card_le_card h1
  rw [card_product, card_univ, h2] at h3
  calc _ ≤ ((Fintype.card Λ * #((range K).image (origin K G η)) : ℕ) : ℝ) := by exact_mod_cast h3
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_of_nonneg_left (card_origin hη hG) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
