module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A random set with many items contains many ordered tuples of
pairwise compatible items. If every item is incompatible with few
others and compatible items are independent, a moment of fixed order
bounds the probability of a large set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count

open Finset MeasureTheory

variable {ι Ω : Type*}

open scoped Classical in
/-- Ordered tuples of pairwise compatible items. -/
def tuples (E : Finset ι) (C : ι → ι → Prop) (m : ℕ) : Finset (Fin m → ι) :=
  (Fintype.piFinset fun _ => E).filter fun s => ∀ i j, i < j → C (s i) (s j)

variable {E T : Finset ι} {C : ι → ι → Prop} {m L : ℕ} {s : Fin m → ι}

theorem mem_tuples : s ∈ tuples E C m ↔ (∀ i, s i ∈ E) ∧ ∀ i j, i < j → C (s i) (s j) := by
  classical
  rw [tuples,mem_filter,Fintype.mem_piFinset]

open scoped Classical in
private theorem extend_card (hs : s ∈ tuples E C m) :
    (E.filter fun e => ∀ j, C e (s j)).card ≤
      ((tuples E C (m+1)).filter fun a => Fin.tail a = s).card := by
  refine card_le_card_of_injOn (fun e => (Fin.cons e s : Fin (m+1) → ι)) (fun e he => ?_)
    fun e _ e' _ h => ?_
  · obtain ⟨he,hc⟩ := mem_filter.mp he
    obtain ⟨hm,hp⟩ := mem_tuples.mp hs
    refine mem_filter.mpr ⟨mem_tuples.mpr ⟨fun i => ?_,fun i j => ?_⟩,Fin.tail_cons ..⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact he
      · exact hm i
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j _ => ?_) j
        exact hc j
      · refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j h => ?_) j
        exact hp i j (Fin.succ_lt_succ_iff.mp h)
  · have h' := congrFun h 0
    exact h'

open scoped Classical in
/-- Choose the items one after another. -/
theorem tuples_lower (hl : ∀ f ∈ E, ∃ D : Finset ι, D.card ≤ L ∧ ∀ e ∈ E, ¬ C e f → e ∈ D) (m : ℕ) :
    (E.card - m*L)^m ≤ (tuples E C m).card := by
  induction m with
  | zero => exact card_pos.mpr ⟨Fin.elim0,mem_tuples.mpr ⟨fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ m ih =>
    have hmap : Set.MapsTo Fin.tail (tuples E C (m+1) : Set (Fin (m+1) → ι)) (tuples E C m) := by
      intro a ha
      obtain ⟨hm,hp⟩ := mem_tuples.mp ha
      exact mem_tuples.mpr ⟨fun i => hm i.succ,
        fun i j h => hp _ _ (Fin.succ_lt_succ_iff.mpr h)⟩
    rw [card_eq_sum_card_fiberwise hmap]
    have hf (s) (hs : s ∈ tuples E C m) : E.card - m*L ≤
        ((tuples E C (m+1)).filter fun a => Fin.tail a = s).card := by
      refine le_trans ?_ (extend_card hs)
      have hsub : E ⊆ (E.filter fun e => ∀ j, C e (s j)) ∪
          univ.biUnion fun j => E.filter fun e => ¬ C e (s j) := by
        intro e he
        by_cases h : ∀ j, C e (s j)
        · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
        · obtain ⟨j,hj⟩ := not_forall.mp h
          exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ j,mem_filter.mpr ⟨he,hj⟩⟩)
      have h₁ := (card_le_card hsub).trans (card_union_le _ _)
      have h₂ : (univ.biUnion fun j => E.filter fun e => ¬ C e (s j)).card ≤ m*L := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ L fun j _ => ?_).trans_eq ?_)
        · obtain ⟨D,hD,hd⟩ := hl _ ((mem_tuples.mp hs).1 j)
          exact (card_le_card fun e he => hd e (mem_filter.mp he).1 (mem_filter.mp he).2).trans hD
        rw [card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ hf)
    rw [smul_eq_mul,pow_succ]
    have h₃ : E.card - (m+1)*L ≤ E.card - m*L :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right L (Nat.le_succ m)) _
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left h₃ m).trans ih) h₃

variable [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- A moment of order m controls the size of the random set. -/
theorem moment_tail {A : ι → Set Ω} {H : Ω → Finset ι} (hh : ∀ z e, e ∈ H z ↔ e ∈ T ∧ z ∈ A e)
    {p K : ℝ} (hp : 0 ≤ p) (hk : 0 < K)
    (hi : ∀ s ∈ tuples T C m, P.real {z | ∀ j, z ∈ A (s j)} ≤ p^m) {G : Set Ω}
    (hl : ∀ z ∈ G, ∀ f ∈ H z, ∃ D : Finset ι, D.card ≤ L ∧ ∀ e ∈ H z, ¬ C e f → e ∈ D)
    (hg : ∀ z ∈ G, K + m*L ≤ ((H z).card : ℝ)) :
    P.real G ≤ (T.card * p / K)^m := by
  classical
  let F (s : Fin m → ι) : Set Ω := {z | ∀ j, z ∈ A (s j)}
  let Z (z : Ω) : ℝ := ∑ s ∈ tuples T C m, (F s).indicator 1 z
  have hz (z : Ω) : Z z = ((tuples (H z) C m).card : ℝ) := by
    have he : tuples (H z) C m = (tuples T C m).filter fun s => z ∈ F s := by
      ext s
      simp only [mem_filter,mem_tuples,hh,F,Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,h.2⟩,fun i => (h.1 i).2⟩,
        fun h => ⟨fun i => ⟨h.1.1 i,h.2 i⟩,h.1.2⟩⟩
    rw [he,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : z ∈ F s
    · rw [Set.indicator_of_mem h,ite_eq_left h,Nat.cast_one,Pi.one_apply]
    · rw [Set.indicator_of_notMem h,ite_eq_right h,Nat.cast_zero]
  have hsub : G ⊆ {z | K^m ≤ Z z} := by
    intro z hG
    have h₁ := hg z hG
    have h₂ : m*L ≤ (H z).card := by
      exact_mod_cast (le_add_of_nonneg_left hk.le).trans h₁
    change K^m ≤ Z z
    rw [hz]
    refine le_trans ?_ (Nat.cast_le.mpr (tuples_lower (hl z hG) m))
    rw [Nat.cast_pow,Nat.cast_sub h₂,Nat.cast_mul]
    exact pow_le_pow_left₀ hk.le (by linarith only [h₁]) m
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun z => (hz z).symm ▸ Nat.cast_nonneg _ : 0 ≤ᵐ[P] Z)
    (Integrable.of_finite (f := Z)) (K^m)
  have hmean : ∫ z, Z z ∂P ≤ (T.card:ℝ)^m * p^m := by
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    have hs (s) (h : s ∈ tuples T C m) : ∫ z, (F s).indicator 1 z ∂P ≤ p^m :=
      (integral_indicator_one (Set.to_countable (F s)).measurableSet).trans_le (hi s h)
    refine (sum_le_card_nsmul _ _ _ hs).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp m)
    have hc : (tuples T C m).card ≤ T.card^m := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact_mod_cast hc
  rw [div_pow,mul_pow,le_div_iff₀' (pow_pos hk m)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hk.le m)).trans
    (hmark.trans hmean)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count
end
