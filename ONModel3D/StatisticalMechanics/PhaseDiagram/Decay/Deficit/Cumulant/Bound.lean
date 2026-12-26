module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Identity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Count

/-! The size of a joint cumulant, lemma 3 of research/phase-diagram/work/deficit-merge.md. The slot
`none` is a function with a second moment only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory Finset Function
open Table.Partition

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {D : ℕ} {G : Option ι → Ω → ℝ}
  {H : ι → ℝ} {C : Finset (Option ι)}

/-- The product of the sizes of the labels in a block. -/
def mass (H : ι → ℝ) (C : Finset (Option ι)) : ℝ := ∏ k ∈ C, k.elim 1 H

/-- The mean of the product over a block. -/
def product (μ : Measure Ω) (G : Option ι → Ω → ℝ) (A : Finset (Option ι)) : ℝ :=
  ∫ ω, ∏ k ∈ A, G k ω ∂μ

/-- The functions of a block have the sizes `H`, and the insertion has second moment one. -/
def Fit (μ : Measure Ω) (D : ℕ) (G : Option ι → Ω → ℝ) (H : ι → ℝ) (C : Finset (Option ι)) : Prop :=
  (∀ k, Tame (G k)) ∧ ∫ ω, G none ω ^ 2 ∂μ ≤ 1 ∧
    ∀ i, some i ∈ C → 0 < H i ∧ Size μ D (H i) (G (some i))

/-- The part of the moment bound needed from an external test. The number of
other variables is bounded by the size of the index type. -/
def Pairs (μ : Measure Ω) (ι : Type) (D : ℕ) (Z : Ω → ℝ) : Prop :=
  ∀ (s : Finset (Option ι)) (F : Option ι → Ω → ℝ) (A : Option ι → ℝ), 2 * #s ≤ D →
    (∀ i ∈ s, Tame (F i)) → (∀ i ∈ s, 0 < A i) → (∀ i ∈ s, Size μ D (A i) (F i)) →
      ∫ ω, |Z ω| * ∏ i ∈ s, |F i ω| ∂μ ≤ ∏ i ∈ s, A i

/-- The label moment bounds with an arbitrary external test. -/
def Tested (μ : Measure Ω) (D : ℕ) (G : Option ι → Ω → ℝ) (H : ι → ℝ) (C : Finset (Option ι)) : Prop :=
  (∀ k, Tame (G k)) ∧ Pairs μ ι D (G none) ∧
    ∀ i, some i ∈ C → 0 < H i ∧ Size μ D (H i) (G (some i))

theorem Tested.subset (h : Tested μ D G H C) {A : Finset (Option ι)} (hA : A ⊆ C) :
    Tested μ D G H A :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i (hA hi)⟩

theorem mass_pos (h : ∀ i, some i ∈ C → 0 < H i) : 0 < mass H C := prod_pos fun k hk => by
  cases k with
  | none => exact one_pos
  | some i => exact h i hk

theorem Fit.subset (h : Fit μ D G H C) {A : Finset (Option ι)} (hA : A ⊆ C) : Fit μ D G H A :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i (hA hi)⟩

theorem Fit.pos (h : Fit μ D G H C) : 0 < mass H C := mass_pos fun i hi => (h.2.2 i hi).1

/-- The product of the sizes with a common factor. -/
theorem mass_scale_le {c : ℝ} (hc : 1 ≤ c) (h : ∀ i, some i ∈ C → 0 < H i) :
    mass (fun l => c * H l) C ≤ c ^ #C * mass H C := by
  have h1 : mass (fun l => c * H l) C ≤ ∏ k ∈ C, c * k.elim 1 H := prod_le_prod₀
    (fun k hk => by
      cases k with
      | none => exact zero_le_one
      | some l => exact mul_nonneg (by linarith) (h l hk).le) fun k _ => by
        cases k with
        | none => simpa using hc
        | some l => exact le_rfl
  rwa [prod_mul_distrib, prod_const] at h1

variable [DecidableEq ι]

theorem mass_update {i : ι} (hi : some i ∉ C) (h : ℝ) : mass (update H i h) C = mass H C :=
  prod_congr rfl fun k hk => by
    cases k with
    | none => rfl
    | some l => exact update_of_ne (fun e : l = i => hi (e ▸ hk)) _ _

theorem mass_insert {i : ι} (hi : some i ∉ C) : mass H (insert (some i) C) = H i * mass H C :=
  prod_insert hi

variable [IsProbabilityMeasure μ]

omit [DecidableEq ι] in
theorem pairs_of_square {Z : Ω → ℝ} (hz : Tame Z) (hs : ∫ ω, Z ω ^ 2 ∂μ ≤ 1) :
    Pairs μ ι D Z :=
  fun s _ _ hd hf ha hm => mean_prod_extra s hd hf ha hm hz hs

omit [DecidableEq ι] in
theorem Fit.tested (h : Fit μ D G H C) : Tested μ D G H C :=
  ⟨h.1,pairs_of_square (h.1 none) h.2.1,h.2.2⟩

theorem Tested.mean (h : Tested μ D G H C) (hD : 2 * #C ≤ D) :
    ∫ ω, ∏ k ∈ C, |G k ω| ∂μ ≤ mass H C := by
  have hs (B : Finset (Option ι)) (hB : B ⊆ C) (hn : none ∉ B) :
      (∀ k ∈ B, 0 < k.elim 1 H) ∧ ∀ k ∈ B, Size μ D (k.elim 1 H) (G k) := by
    constructor <;> intro k hk <;> cases k with
      | none => exact absurd hk hn
      | some i => first | exact (h.2.2 i (hB hk)).1 | exact (h.2.2 i (hB hk)).2
  by_cases hn : none ∈ C
  · have hc := card_erase_add_one hn
    obtain ⟨h1, h2⟩ := hs _ (erase_subset none C) (notMem_erase _ _)
    have := h.2.1 (C.erase none) G _ (by omega) (fun k _ => h.1 k) h1 h2
    simp only [fun ω => mul_prod_erase C (fun k => |G k ω|) hn] at this
    refine this.trans_eq ?_
    rw [mass, ← mul_prod_erase C (fun k => k.elim 1 H) hn, Option.elim_none, one_mul]
  · obtain ⟨h1, h2⟩ := hs C subset_rfl hn
    exact mean_prod C (by omega) (fun k _ => h.1 k) h1 h2

theorem Fit.mean (h : Fit μ D G H C) (hD : 2 * #C ≤ D) :
    ∫ ω, ∏ k ∈ C, |G k ω| ∂μ ≤ mass H C :=
  h.tested.mean hD

theorem Tested.abs_product_le (h : Tested μ D G H C) (hD : 2 * #C ≤ D) : |product μ G C| ≤ mass H C := by
  refine le_trans ?_ (h.mean hD)
  simp only [← abs_prod]
  exact abs_integral_le_integral_abs

theorem Fit.abs_product_le (h : Fit μ D G H C) (hD : 2 * #C ≤ D) : |product μ G C| ≤ mass H C :=
  h.tested.abs_product_le hD

/-- One more factor with its own size. -/
theorem Tested.mean_insert (h : Tested μ D G H C) {i : ι} (hi : some i ∉ C) (hD : 2 * (#C + 1) ≤ D)
    {Y : Ω → ℝ} (hY : Tame Y) {a : ℝ} (ha : 0 < a) (hs : Size μ D a Y) :
    ∫ ω, |Y ω| * ∏ k ∈ C, |G k ω| ∂μ ≤ a * mass H C := by
  have hf : Tested μ D (update G (some i) Y) (update H i a) (insert (some i) C) := by
    refine ⟨fun k => ?_, ?_, fun l hl => ?_⟩
    · by_cases hk : k = some i
      · rw [hk, update_self]; exact hY
      · rw [update_of_ne hk]; exact h.1 k
    · rw [update_of_ne (Option.some_ne_none i).symm]; exact h.2.1
    · by_cases hk : l = i
      · rw [hk, update_self, update_self]; exact ⟨ha, hs⟩
      · rw [update_of_ne hk, update_of_ne fun e => hk (Option.some.inj e)]
        exact h.2.2 l (mem_of_mem_insert_of_ne hl fun e => hk (Option.some.inj e))
  have := hf.mean (by rwa [card_insert_of_notMem hi])
  rw [mass_insert hi, update_self, mass_update hi] at this
  refine le_of_eq_of_le (congrArg _ (funext fun ω => ?_)) this
  rw [prod_insert hi, update_self]
  exact congrArg _ (prod_congr rfl fun k hk => by rw [update_of_ne (fun e : k = some i => hi (e ▸ hk))])

theorem Fit.mean_insert (h : Fit μ D G H C) {i : ι} (hi : some i ∉ C) (hD : 2 * (#C + 1) ≤ D)
    {Y : Ω → ℝ} (hY : Tame Y) {a : ℝ} (ha : 0 < a) (hs : Size μ D a Y) :
    ∫ ω, |Y ω| * ∏ k ∈ C, |G k ω| ∂μ ≤ a * mass H C :=
  h.tested.mean_insert hi hD hY ha hs

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
/-- A cumulant from a common bound for all partitions. -/
theorem abs_cum_le_of [DecidableEq ι] (hC : C.Nonempty) {X : ℝ}
    (h : ∀ π : Finpartition C, ∏ A ∈ π.parts, |product μ G A| ≤ X) :
    |cum μ G C| ≤ (#C : ℝ) ^ (2 * #C) * X := by
  have hX (π : Finpartition C) : 0 ≤ X := (prod_nonneg fun _ _ => abs_nonneg _).trans (h π)
  have h1 (π : Finpartition C) : |(-1) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : ℝ) *
      ∏ A ∈ π.parts, product μ G A| ≤ (#C : ℝ) ^ #C * X := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_prod]
    refine mul_le_mul ?_ (h π) (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have := (Nat.factorial_le ((Nat.sub_le _ 1).trans π.card_parts_le_card)).trans
      (Nat.factorial_le_pow #C)
    exact_mod_cast this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun π _ => h1 π).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, two_mul, pow_add, mul_assoc]
  refine mul_le_mul_of_nonneg_right (card_partition_le C) (mul_nonneg (by positivity) ?_)
  exact hX (.indiscrete hC.ne_empty)

/-- Lemma 3.1. -/
theorem Tested.abs_cum_le (h : Tested μ D G H C) (hC : C.Nonempty) (hD : 2 * #C ≤ D) :
    |cum μ G C| ≤ (#C : ℝ) ^ (2 * #C) * mass H C := by
  refine abs_cum_le_of hC fun π => ?_
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun A hA => ?_).trans_eq
    (prod_part π fun k => k.elim 1 H)
  have := card_le_card (π.subset hA)
  exact (h.subset (π.subset hA)).abs_product_le (by omega)

theorem abs_cum_le (h : Fit μ D G H C) (hC : C.Nonempty) (hD : 2 * #C ≤ D) :
    |cum μ G C| ≤ (#C : ℝ) ^ (2 * #C) * mass H C :=
  h.tested.abs_cum_le hC hD

/-- Lemma 3.1 with a gain in all means which contain one label. -/
theorem Tested.abs_cum_small {i : ι} (hi : some i ∈ C) (hD : 2 * #C ≤ D) {δ : ℝ} (hδ : 0 ≤ δ)
    (hH : 0 < H i) (h : Tested μ D G H (C.erase (some i)))
    (hs : ∀ A ⊆ C.erase (some i),
      |∫ ω, G (some i) ω * ∏ k ∈ A, G k ω ∂μ| ≤ δ * (H i * mass H A)) :
    |cum μ G C| ≤ δ * ((#C : ℝ) ^ (2 * #C) * mass H C) := by
  rw [mul_left_comm]
  refine abs_cum_le_of ⟨_, hi⟩ fun π => ?_
  obtain ⟨A, hA, hiA⟩ := π.exists_mem hi
  have pos (B) (hB : B ⊆ C) : 0 ≤ mass H B := (mass_pos fun l hl => by
    by_cases e : l = i
    · rw [e]; exact hH
    · exact (h.2.2 l (mem_erase.2 ⟨fun k => e (Option.some.inj k), hB hl⟩)).1).le
  have hAC := π.subset hA
  have h1 : |product μ G A| ≤ δ * mass H A := by
    have := hs (A.erase (some i)) (erase_subset_erase _ hAC)
    rw [← insert_erase hiA, mass_insert (notMem_erase _ _), product]
    simpa only [prod_insert (notMem_erase (some i) A)] using this
  have h2 (B) (hB : B ∈ π.parts.erase A) : |product μ G B| ≤ mass H B := by
    obtain ⟨hBA, hB⟩ := mem_erase.1 hB
    have hBC := π.subset hB
    have hiB : some i ∉ B := fun hiB => hBA (π.eq_of_mem_parts hB hA hiB hiA)
    have := card_le_card hBC
    exact (h.subset fun k hk => mem_erase.2 ⟨fun e => hiB (e ▸ hk), hBC hk⟩).abs_product_le
      (by omega)
  calc ∏ B ∈ π.parts, |product μ G B| = |product μ G A| * ∏ B ∈ π.parts.erase A, |product μ G B| :=
        (mul_prod_erase _ _ hA).symm
    _ ≤ δ * mass H A * ∏ B ∈ π.parts.erase A, mass H B :=
        mul_le_mul h1 (prod_le_prod₀ (fun _ _ => abs_nonneg _) h2)
          (prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hδ (pos A hAC))
    _ = δ * mass H C := by
        rw [mul_assoc, mul_prod_erase _ (mass H) hA]
        exact congrArg _ (prod_part π fun k => k.elim 1 H)

theorem abs_cum_small {i : ι} (hi : some i ∈ C) (hD : 2 * #C ≤ D) {δ : ℝ} (hδ : 0 ≤ δ)
    (hH : 0 < H i) (h : Fit μ D G H (C.erase (some i)))
    (hs : ∀ A ⊆ C.erase (some i),
      |∫ ω, G (some i) ω * ∏ k ∈ A, G k ω ∂μ| ≤ δ * (H i * mass H A)) :
    |cum μ G C| ≤ δ * ((#C : ℝ) ^ (2 * #C) * mass H C) :=
  h.tested.abs_cum_small hi hD hδ hH hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
