module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Length.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Sum

/-! A fourth moment bound for Appell readings with a distinct scale on every input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition MeasureTheory

variable {Ω I : Type} [MeasurableSpace Ω] [DecidableEq I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : I → Ω → ℝ} {s : I → ℝ} {n : ℕ}

theorem light_cumulant (h : ∀ i, Light μ (U i) (s i)) (B : Finset I) (hn : #B ≤ n) :
    |Tensor.cumulant (state μ) U B| ≤ ∏ i ∈ B, 4 * (n:ℝ)^4 * s i := by
  let w (i) := 4 * (n:ℝ)^2 * s i
  have hw : 0 ≤ ∏ i ∈ B, w i := prod_nonneg fun i _ => mul_nonneg (by positivity) (h i).pos.le
  have h₁ (π : Finpartition B) :
      |(-1)^(#π.parts - 1) * ((#π.parts - 1).factorial:ℝ) *
        ∏ A ∈ π.parts, state μ (fun σ => ∏ i ∈ A, U i σ)| ≤
        (n:ℝ)^#B * ∏ i ∈ B, w i := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_prod, ← prod_part π w]
    refine mul_le_mul ?_ (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun A hA =>
      light_product h A ((card_le_card (π.subset hA)).trans hn))
      (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    exact_mod_cast (Nat.factorial_le ((Nat.sub_le _ 1).trans π.card_parts_le_card)).trans
      ((Nat.factorial_le_pow #B).trans (Nat.pow_le_pow_left hn #B))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun π _ => h₁ π).trans ?_)
  rw [nsmul_eq_mul, card_univ]
  refine (mul_le_mul_of_nonneg_right ((card_partition_le B).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) _)) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by unfold w; ring

theorem expo_abs_le {c : Series I ℝ} {w : I → ℝ} (B : Finset I) (hn : #B ≤ n)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ A ⊆ B, A.Nonempty → |c A| ≤ ∏ i ∈ A, w i) :
    |expo c B| ≤ ∏ i ∈ B, n * w i := by
  let a : Series I ℝ := fun A => |c A|
  have he : |expo c B| ≤ expo a B := by
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun π _ => ?_)
    exact abs_prod _ _
  refine he.trans ((expo_le (w := w) (fun A ha hb =>
    ⟨abs_nonneg _, h A ha hb⟩)).trans ?_)
  rw [prod_mul_distrib, prod_const]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) _)
    (prod_nonneg fun i _ => hw i)

variable [Fintype I]

/-- The fourth power has four labelled copies of the slots. After the removal of
the cumulants only blocks meeting at least two copies remain. -/
theorem fourth_formula (h : ∀ i, Table.Moment.Bounded (U i)) :
    (∫ σ, Tensor.appell (state μ) U id σ ^ 4 ∂μ) =
      expo (cross (Prod.fst : Fin 4 × I → Fin 4)
        (cumul (state μ) (fun j : Fin 4 × I => U j.2))) univ := by
  let e (j : Fin 4) : I ↪ Fin 4 × I := ⟨fun i => (j,i), fun _ _ h => congrArg Prod.snd h⟩
  have he (j) : univ.filter (fun i : Fin 4 × I => i.1 = j) = univ.map (e j) := by
    ext ⟨u,i⟩
    rw [mem_filter, mem_map]
    exact ⟨fun h => ⟨i, mem_univ _, Prod.ext h.2.symm rfl⟩, fun ⟨_, _, h⟩ =>
      ⟨mem_univ _, (congrArg Prod.fst h).symm⟩⟩
  have h₁ : state μ (fun _ => 1) = 1 := by simp [state]
  have hl : Linear (state μ) (fun j : Fin 4 × I => U j.2) :=
    expectation_state.linearOn h _ Prod.snd
  rw [← mean_cross hl h₁]
  refine congrArg (state μ) (funext fun σ => ?_)
  have hpart (j : Fin 4) :
      wick (cumul (state μ) (fun a : Fin 4 × I => U a.2)) (fun a : Fin 4 × I => U a.2 σ)
        (univ.filter fun i : Fin 4 × I => i.1 = j) = Tensor.appell (state μ) U id σ := by
    rw [he, Tensor.appell, corrected_eq]
    refine (congrArg (fun t : Series I ℝ => t univ)
      (pull_wick (e j) _ _)).trans ?_
    exact wick_congr _ fun A _ hA => cumulant_map (state μ) (e j) (fun a => U a.2) hA
  simp only [hpart, prod_const, card_univ, Fintype.card_fin]

theorem light_appell (h : ∀ i, Light μ (U i) (s i)) (hn : 4 * Fintype.card I ≤ n) :
    (∫ σ, Tensor.appell (state μ) U id σ ^ 4 ∂μ) ≤
      (∏ i, 4 * (n:ℝ)^5 * s i)^4 := by
  rw [fourth_formula (fun i => (h i).bounded)]
  let w (a : Fin 4 × I) := 4 * (n:ℝ)^4 * s a.2
  have hw (a) : 0 ≤ w a := mul_nonneg (by positivity) (h a.2).pos.le
  have hn' : #(univ : Finset (Fin 4 × I)) ≤ n := by simpa
  refine (le_abs_self _).trans ((expo_abs_le (w := w) _ hn' hw ?_).trans_eq ?_)
  · intro B hB _
    rw [cross, Series.cut]
    split
    · exact light_cumulant (fun a : Fin 4 × I => h a.2) B ((card_le_card hB).trans hn')
    · rw [abs_zero]
      exact prod_nonneg fun i _ => hw i
  · have he (a : Fin 4 × I) : (n:ℝ) * w a = 4 * (n:ℝ)^5 * s a.2 := by unfold w; ring
    simp only [he, Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
