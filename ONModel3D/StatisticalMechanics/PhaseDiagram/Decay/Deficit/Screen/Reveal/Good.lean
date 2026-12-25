module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Sweep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Keep

/-! The configurations which are kept with the reports of a revealing protocol: their mass
and the moments of the combinations of signals. The end of the first section of
non-gaussianity/positive/coarse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} [Fintype V] [Fintype I] [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K}
  {q : V → Ω → ℝ} {μ : Measure Ω} {W : V → ℝ} {E : Record K → Prop} {X : I → Ω → ℝ}
  {a B ε η κ m : ℝ} {n : ℕ}

open scoped Classical in
/-- The good records and configurations. -/
def good (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (E : Record K → Prop) (η : ℝ)
    (X : I → Ω → ℝ) (κ : ℝ) (ξ : Record K) (ω : Ω) : ℝ :=
  if E ξ ∧ (∀ x, |q x ω - P.cond q μ K (fun _ => q x) ξ| ≤ η) ∧ ∀ i, |X i ω| ≤ κ then 1 else 0

/-- The proportion of good records of a configuration. -/
def survive (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (E : Record K → Prop) (η : ℝ)
    (X : I → Ω → ℝ) (κ : ℝ) (ω : Ω) : ℝ :=
  (∑ ξ, good P q μ E η X κ ξ ω * P.like q K ξ ω) / 2 ^ K

theorem good_mem (ξ : Record K) (ω : Ω) :
    0 ≤ good P q μ E η X κ ξ ω ∧ good P q μ E η X κ ξ ω ≤ 1 := by
  rw [good]
  split_ifs <;> norm_num

theorem good_measurable (hq : Signal q) (hX : ∀ i, Measurable (X i))
    (ξ : Record K) : Measurable (good P q μ E η X κ ξ) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter ((MeasurableSet.iInter fun x =>
    measurableSet_le ((hq.measurable x).sub_const _).abs measurable_const).inter
      (MeasurableSet.iInter fun i => measurableSet_le (hX i).abs measurable_const))

theorem survive_measurable (hq : Signal q) (hX : ∀ i, Measurable (X i)) :
    Measurable (survive P q μ E η X κ) :=
  (Finset.measurable_fun_sum _ fun ξ _ =>
    (good_measurable hq hX ξ).mul (like_measurable hq K ξ)).div_const _

theorem survive_mem (hq : Regular q μ) (ω : Ω) :
    0 ≤ survive P q μ E η X κ ω ∧ survive P q μ E η X κ ω ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun ξ _ =>
    mul_nonneg (good_mem ξ ω).1 (P.like_pos hq K ξ ω).le) (by positivity), ?_⟩
  rw [survive, div_le_one (by positivity)]
  have h1 := P.sum_like (q := q) (Nat.zero_le 0) (Nat.zero_le K) le_rfl
    (known_const (1:ℝ)) (fun _ => true) ω
  simp only [block_zero, one_mul, Protocol.like_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  refine (Finset.sum_le_sum fun ξ _ => mul_le_of_le_one_left (P.like_pos hq K ξ ω).le
    (good_mem ξ ω).2).trans (h1.trans_le ?_)
  simp

/-- A configuration with a good record has small readings. -/
theorem small_of_survive {ω : Ω} (h : survive P q μ E η X κ ω ≠ 0) (i : I) : |X i ω| ≤ κ := by
  by_contra hi
  refine h ?_
  rw [survive, Finset.sum_eq_zero fun ξ _ => ?_, zero_div]
  rw [good, ite_eq_right fun h' => hi (h'.2.2 i), zero_mul]

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integral_survive (hq : Signal q) (hX : ∀ i, Measurable (X i)) {F : Ω → ℝ}
    (hF : Integrable F μ) : ∫ ω, survive P q μ E η X κ ω * F ω ∂μ =
      P.total q μ fun ξ ω => good P q μ E η X κ ξ ω * F ω := by
  have hq' := hq.regular μ
  rw [Protocol.total, ← integral_finsetSum _ fun ξ _ => P.integrable_mul hq' K ξ
    (hF.bdd_mul (c := 1) (good_measurable hq hX ξ).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (good_mem ξ ω).1]
        exact (good_mem ξ ω).2)), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [survive]
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  exact congrArg (· / _) (Finset.sum_congr rfl fun ξ _ => by ring)

omit [Fintype V] in
theorem total_record [DecidablePred E] (hq : Regular q μ) (Y : Record K → ℝ) :
    P.cond q μ 0 (fun ξ _ => if E ξ then Y ξ else 0) (fun _ => true) =
      ∑ ξ with E ξ, P.law q μ (fun _ _ => 1) ξ * Y ξ := by
  rw [← P.total_eq hq, ← Protocol.mean, P.mean_law, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> simp

/-- The mass of the configurations which are not kept. -/
theorem lost_survive (hq : Signal q) (hX : ∀ i, Measurable (X i)) (ha : 0 < a) (hη : 0 < η)
    (h : Revealed P q μ W E B ε m n) (he : ∀ i, Integrable (fun ω => Real.exp (|X i ω| / a)) μ) :
    1 - ∫ ω, survive P q μ E η X κ ω ∂μ ≤ m + Fintype.card V * ((η ^ 2)⁻¹ * ε) +
      ∑ i, Real.exp (-(κ / a)) * ∫ ω, Real.exp (|X i ω| / a) ∂μ := by
  classical
  have hq' := hq.regular μ
  let ξ₀ : Record K := fun _ => true
  have hg (ξ : Record K) : Integrable (good P q μ E η X κ ξ) μ :=
    Integrable.of_bound (good_measurable hq hX ξ).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (good_mem ξ ω).1]
      exact (good_mem ξ ω).2)
  have h1 := integral_survive (P := P) (E := E) (η := η) (κ := κ) hq hX (μ := μ)
    (integrable_const (1:ℝ))
  simp only [mul_one] at h1
  have hs (x : V) (ξ : Record K) :
      Integrable (fun ω => (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2) μ :=
    (Tame.integrable ⟨((hq.measurable x).sub_const _).pow_const 2,
      (1 + |P.cond q μ K (fun _ => q x) ξ|) ^ 2, fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
          (add_le_add_left (hq.bounded x ω) _)) 2⟩)
  have h2 (ξ : Record K) (ω : Ω) : 1 - good P q μ E η X κ ξ ω ≤ (if ¬E ξ then 1 else 0) +
      ∑ x, (η ^ 2)⁻¹ * (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2 +
        ∑ i, Real.exp (-(κ / a)) * Real.exp (|X i ω| / a) := by
    have h3 : 0 ≤ ∑ x, (η ^ 2)⁻¹ * (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2 :=
      Finset.sum_nonneg fun x _ => by positivity
    have h4 : 0 ≤ ∑ i, Real.exp (-(κ / a)) * Real.exp (|X i ω| / a) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h5 : (0:ℝ) ≤ if ¬E ξ then 1 else 0 := by split_ifs <;> norm_num
    by_cases hE : E ξ
    · by_cases hx : ∀ x, |q x ω - P.cond q μ K (fun _ => q x) ξ| ≤ η
      · by_cases hi : ∀ i, |X i ω| ≤ κ
        · rw [good, ite_eq_left ⟨hE, hx, hi⟩]
          linarith
        · push Not at hi
          obtain ⟨i, hi⟩ := hi
          have h6 := Finset.single_le_sum (f := fun i => Real.exp (-(κ / a)) *
            Real.exp (|X i ω| / a)) (fun i _ => by positivity) (Finset.mem_univ i)
          have h7 : 1 ≤ Real.exp (-(κ / a)) * Real.exp (|X i ω| / a) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith [div_le_div_of_nonneg_right hi.le ha.le])
          linarith [(good_mem (P := P) (q := q) (μ := μ) (E := E) (η := η) (X := X) (κ := κ)
            ξ ω).1]
      · push Not at hx
        obtain ⟨x, hx⟩ := hx
        have h6 := Finset.single_le_sum (f := fun x => (η ^ 2)⁻¹ *
          (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2) (fun i _ => by positivity)
          (Finset.mem_univ x)
        have h7 : 1 ≤ (η ^ 2)⁻¹ * (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2 := by
          rw [inv_mul_eq_div, one_le_div (by positivity), ← sq_abs (q x ω - _)]
          exact pow_le_pow_left₀ hη.le hx.le 2
        linarith [(good_mem (P := P) (q := q) (μ := μ) (E := E) (η := η) (X := X) (κ := κ)
          ξ ω).1]
    · rw [ite_eq_left hE] at h5 ⊢
      linarith [(good_mem (P := P) (q := q) (μ := μ) (E := E) (η := η) (X := X) (κ := κ) ξ ω).1]
  have h8 (x : V) (ξ : Record K) := (hs x ξ).const_mul (η ^ 2)⁻¹
  have h9 (i : I) := (he i).const_mul (Real.exp (-(κ / a)))
  have h10 := P.cond_mono (k := 0) (ξ := ξ₀) (Φ := fun ξ ω => 1 - good P q μ E η X κ ξ ω)
    (Ψ := fun ξ ω => (if ¬E ξ then 1 else 0) +
      ∑ x, (η ^ 2)⁻¹ * (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2 +
        ∑ i, Real.exp (-(κ / a)) * Real.exp (|X i ω| / a)) hq'
    (fun ξ => (integrable_const 1).sub (hg ξ))
    (fun ξ => ((integrable_const _).add (integrable_finsetSum _ fun x _ => h8 x ξ)).add
      (integrable_finsetSum _ fun i _ => h9 i)) h2
  rw [P.cond_sub hq' (fun _ => integrable_const _) hg, P.cond_const hq',
    P.cond_add (Φ := fun ξ ω => (if ¬E ξ then 1 else 0) +
      ∑ x, (η ^ 2)⁻¹ * (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2) hq'
      (fun ξ => (integrable_const _).add (integrable_finsetSum _ fun x _ => h8 x ξ))
      (fun _ => integrable_finsetSum _ fun i _ => h9 i),
    P.cond_add hq' (fun _ => integrable_const _)
      (fun ξ => integrable_finsetSum _ fun x _ => h8 x ξ),
    P.cond_sum hq' _ (fun x _ ξ => h8 x ξ),
    P.cond_sum hq' (Φ := fun i _ ω => Real.exp (-(κ / a)) * Real.exp (|X i ω| / a)) _
      (fun i _ _ => h9 i)] at h10
  have h11 := total_record (P := P) (E := fun ξ => ¬E ξ) hq' fun _ => 1
  simp only [mul_one] at h11
  rw [h1, P.total_eq hq' _ ξ₀]
  refine h10.trans (add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun i _ => ?_))
  · exact h11.trans_le h.lost
  · rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
    rw [P.cond_smul, ← P.total_eq hq']
    exact mul_le_mul_of_nonneg_left (h.close x) (by positivity)
  · rw [P.cond_smul, P.cond_posterior hq' (he i)]
    simp [Protocol.mass_zero, Protocol.like_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
