module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals

/-! The shape weight of a table, positive/ladder.md. The label of the rank `k ≥ L` from the front
pays `k ^ A` times its distance from the last label. The sum is taken over the levels between
the last label and the front: a level pays the load of the number of labels above it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Shape

open Finset

/-- The sum of the weights of the ranks from `L` to `m`. -/
def load (A : ℝ) (L m : ℕ) : ℝ := ∑ k ∈ Icc L m, (k:ℝ) ^ A

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The number of labels above a level. -/
def above (h : ι → ℕ) (t : ℕ) : ℕ := #{a | t < h a}

/-- The cost of the heights above the level `b`, for heights at most `T`. -/
def costFrom (A : ℝ) (L T b : ℕ) (h : ι → ℕ) : ℝ := ∑ t ∈ Ico b T, load A L (above h t)

open scoped Classical in
/-- The cost of the heights above the last label. -/
def cost (A : ℝ) (L T : ℕ) (h : ι → ℕ) : ℝ :=
  ∑ t ∈ range T, if ∃ a, h a ≤ t then load A L (above h t) else 0

/-- The shape weight. -/
def weight (A : ℝ) (L T : ℕ) (h : ι → ℕ) : ℝ := Real.exp (-(cost A L T h / T))

variable {A : ℝ} {L T : ℕ} {h : ι → ℕ}

theorem load_nonneg (A : ℝ) (L m : ℕ) : 0 ≤ load A L m :=
  sum_nonneg fun k _ => Real.rpow_nonneg k.cast_nonneg A

theorem load_mono (A : ℝ) (L : ℕ) : Monotone (load A L) := fun _ _ hm =>
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hm) fun k _ _ =>
    Real.rpow_nonneg k.cast_nonneg A

theorem load_succ {m : ℕ} (hm : L ≤ m + 1) : load A L (m+1) = load A L m + ((m+1 : ℕ) : ℝ) ^ A :=
  sum_Icc_succ_top hm _

theorem load_ge {m : ℕ} (hm : L ≤ m) : (m:ℝ) ^ A ≤ load A L m :=
  single_le_sum (f := fun k : ℕ => (k:ℝ) ^ A) (fun k _ => Real.rpow_nonneg k.cast_nonneg A)
    (mem_Icc.mpr ⟨hm,le_rfl⟩)

theorem load_le (hA : 0 ≤ A) (hL : 1 ≤ L) (m : ℕ) : load A L m ≤ (m:ℝ) ^ (A+1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [load,Icc_eq_empty (by omega),sum_empty]
    positivity
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine (sum_le_card_nsmul _ _ ((m:ℝ) ^ A) fun k hk => ?_).trans ?_
  · exact Real.rpow_le_rpow k.cast_nonneg (Nat.cast_le.mpr (mem_Icc.mp hk).2) hA
  · rw [nsmul_eq_mul,Real.rpow_add_one hm'.ne',mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (Real.rpow_nonneg hm'.le A)
    rw [Nat.card_Icc]
    omega

theorem above_anti (h : ι → ℕ) : Antitone (above h) := fun _ _ ht =>
  card_le_card fun a ha => mem_filter.mpr ⟨mem_univ a,ht.trans_lt (mem_filter.mp ha).2⟩

theorem above_comp (φ : κ ↪ ι) (t : ℕ) : above (h ∘ φ) t ≤ above h t := by
  rw [above,above,← card_map φ]
  refine card_le_card fun a ha => ?_
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩

theorem cost_nonneg : 0 ≤ cost A L T h := sum_nonneg fun t _ => by
  split_ifs
  · exact load_nonneg _ _ _
  · exact le_rfl

theorem weight_pos : 0 < weight A L T h := Real.exp_pos _

theorem weight_le_one : weight A L T h ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg cost_nonneg T.cast_nonneg))

/-- Removing labels lowers the cost. -/
theorem cost_comp (φ : κ ↪ ι) : cost A L T (h ∘ φ) ≤ cost A L T h := by
  refine sum_le_sum fun t _ => ?_
  by_cases h₁ : ∃ b, (h ∘ φ) b ≤ t
  · have h₂ : ∃ a, h a ≤ t := h₁.imp' φ fun _ hb => hb
    rw [ite_eq_left h₁,ite_eq_left h₂]
    exact load_mono A L (above_comp φ t)
  · rw [ite_eq_right h₁]
    split_ifs
    · exact load_nonneg _ _ _
    · exact le_rfl

theorem weight_comp (φ : κ ↪ ι) : weight A L T h ≤ weight A L T (h ∘ φ) :=
  Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (cost_comp φ) T.cast_nonneg))

/-- The cost above a level which is not below the last label. -/
theorem costFrom_le {b : ℕ} (hb : ∃ a, h a ≤ b) : costFrom A L T b h ≤ cost A L T h := by
  rw [costFrom,cost]
  refine le_trans (sum_le_sum (g := fun t => if ∃ a, h a ≤ t then load A L (above h t) else 0)
    fun t ht => ?_) (sum_le_sum_of_subset_of_nonneg
      (fun t ht => mem_range.mpr (mem_Ico.mp ht).2) fun t _ _ => ?_)
  · rw [ite_eq_left (hb.imp fun _ ha => ha.trans (mem_Ico.mp ht).1)]
  · split_ifs
    · exact load_nonneg _ _ _
    · exact le_rfl

/-- Many labels far above the last one are expensive. -/
theorem cost_far {a₀ : ι} {l m : ℕ} (hl : h a₀ + l ≤ T) (hm : m ≤ above h (h a₀ + l - 1)) :
    l * load A L m ≤ cost A L T h := by
  refine le_trans ?_ (costFrom_le (b := h a₀) ⟨a₀,le_rfl⟩)
  have h₁ : ∑ _t ∈ Ico (h a₀) (h a₀ + l), load A L m = l * load A L m := by
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_cancel_left]
  rw [← h₁,costFrom]
  refine (sum_le_sum fun t ht => load_mono A L (hm.trans (above_anti h ?_))).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hl) fun t _ _ => load_nonneg _ _ _)
  have := (mem_Ico.mp ht).2
  omega

/-- Adding a label at the end costs the load of all labels for every level below the others. -/
theorem cost_option {i : ℕ} {a₀ : ι} (hmin : ∀ a, h a₀ ≤ h a) (hi : i ≤ h a₀) :
    cost A L T (fun o : Option ι => o.elim i h) ≤
      cost A L T h + (h a₀ - i : ℕ) * load A L (Fintype.card ι) := by
  classical
  have ha (t : ℕ) (ht : i ≤ t) : above (fun o : Option ι => o.elim i h) t = above h t := by
    refine Eq.trans (b := #(({a | t < h a} : Finset ι).map Function.Embedding.some))
      (congrArg card (Finset.ext fun o => ?_)) (card_map _)
    cases o with
    | none => simp [ht]
    | some a => simp
  have h₁ (t : ℕ) : (if ∃ o : Option ι, o.elim i h ≤ t then
      load A L (above (fun o : Option ι => o.elim i h) t) else 0) ≤
        (if ∃ a, h a ≤ t then load A L (above h t) else 0) +
          if t ∈ Ico i (h a₀) then load A L (Fintype.card ι) else 0 := by
    by_cases ht : i ≤ t
    · rw [ite_eq_left (⟨none,ht⟩ : ∃ o : Option ι, o.elim i h ≤ t),ha t ht]
      by_cases ht' : h a₀ ≤ t
      · rw [ite_eq_left (⟨a₀,ht'⟩ : ∃ a, h a ≤ t)]
        exact le_add_of_nonneg_right (by split_ifs <;> [exact load_nonneg _ _ _; exact le_rfl])
      · rw [ite_eq_left (mem_Ico.mpr ⟨ht,not_le.mp ht'⟩)]
        refine le_add_of_nonneg_of_le (by split_ifs <;> [exact load_nonneg _ _ _; exact le_rfl])
          (load_mono A L (card_filter_le _ _))
    · rw [ite_eq_right]
      · exact add_nonneg (by split_ifs <;> [exact load_nonneg _ _ _; exact le_rfl])
          (by split_ifs <;> [exact load_nonneg _ _ _; exact le_rfl])
      · rintro ⟨o,ho⟩
        cases o with
        | none => exact ht ho
        | some a => exact ht (hi.trans ((hmin a).trans ho))
  refine (sum_le_sum fun t _ => h₁ t).trans ?_
  rw [sum_add_distrib]
  refine add_le_add_right ?_ _
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (t := Ico i (h a₀)) (fun t ht => (mem_filter.mp ht).2)
    fun _ _ _ => load_nonneg _ _ _).trans_eq ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Shape
end
