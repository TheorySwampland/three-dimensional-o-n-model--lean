module

public import ONModel3D.StatisticalMechanics.Window
public import ONModel3D.StatisticalMechanics.Region

/-! A dimension-independent high-temperature bound for one-site resampling.
The constants allow overcounting the size of the local neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem incident_singleton_card (y : Site) : (incidentBonds {y}).card ≤ 6 := by
  unfold incidentBonds
  dsimp only
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans ?_)
  simp

theorem neighborhood_singleton_card (y : Site) : (neighborhood {y}).card ≤ 13 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h := incident_singleton_card y
  refine (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans h) (Finset.card_image_le.trans h))) _).trans ?_
  simp

theorem singleton_weight_bounds (hβ : |β| ≤ 1/1000) (y : Site)
    (σ : SpinConfiguration N) (η : Pattern N {y}) :
    weight β {y} (fun x => (σ x).val) η ∈ Set.Icc (993/1000 : ℝ) (1007/1000) := by
  let τ := fillRegion {y} σ η
  let v (e : Site × Fin 3) := ⟪(τ e.1).val,(τ (target e)).val⟫_ℝ
  have hv (e) : ‖v e‖ ≤ 1 := by
    simpa [v,norm_eq_of_mem_sphere] using
      norm_inner_le_norm (𝕜 := ℝ) (τ e.1).val (τ (target e)).val
  let E := ∑ e ∈ incidentBonds {y}, v e
  have he : |E| ≤ 6 := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ v).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) (fun i _ => hv i)).trans ?_
    simpa only [nsmul_eq_mul,mul_one] using (show ((incidentBonds {y}).card : ℝ) ≤ 6 by
      exact_mod_cast incident_singleton_card y)
  have hh : |β * E| ≤ (1/1000 : ℝ) * 6 := by
    rw [abs_mul]
    exact mul_le_mul hβ he (abs_nonneg _) (by norm_num)
  rw [weight_fill]
  change Real.exp (β * E) ∈ _
  constructor
  · exact le_trans (by linarith [(abs_le.mp hh).1] : 993/1000 ≤ β * E + 1)
      (Real.add_one_le_exp _)
  · refine (Real.exp_le_exp.mpr (abs_le.mp hh).2).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem singleton_density_bounds (hβ : |β| ≤ 1/1000) (y : Site)
    (σ : SpinConfiguration N) (η : Pattern N {y}) :
    conditionalDensity β {y} σ η ∈ Set.Icc (985/1000 : ℝ) (1015/1000) := by
  let b := fun x => (σ x).val
  let z := ∫ ξ, weight β {y} b ξ ∂reference N {y}
  have hl : 993/1000 ≤ z := by
    simpa [z,b] using integral_mono (μ := reference N {y}) (integrable_const (993/1000 : ℝ))
      (integrable_weight β {y} b) (fun ξ => (singleton_weight_bounds hβ y σ ξ).1)
  have hu : z ≤ 1007/1000 := by
    simpa [z,b] using integral_mono (μ := reference N {y}) (integrable_weight β {y} b)
      (integrable_const (1007/1000 : ℝ)) (fun ξ => (singleton_weight_bounds hβ y σ ξ).2)
  have hz : 0 < z := partition_pos _ _ _
  obtain ⟨h1,h2⟩ := singleton_weight_bounds hβ y σ η
  change weight β {y} b η / z ∈ _
  constructor
  · rw [le_div_iff₀ hz]
    exact le_trans (by linarith : 985/1000 * z ≤ 993/1000) h1
  · rw [div_le_iff₀ hz]
    exact h2.trans (by linarith)

theorem singleton_density_diff (hβ : |β| ≤ 1/1000) (y : Site)
    (σ τ : SpinConfiguration N) (η : Pattern N {y}) :
    ‖conditionalDensity β {y} σ η - conditionalDensity β {y} τ η‖ ≤ 1/32 := by
  obtain ⟨ha,hb⟩ := singleton_density_bounds hβ y σ η
  obtain ⟨hc,hd⟩ := singleton_density_bounds hβ y τ η
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  constructor <;> linarith
variable {Λ : Finset Site}

theorem integral_against_density (β : ℝ) (σ : SpinConfiguration N)
    (H : Pattern N Λ → ℝ) :
    (∫ η, H η * conditionalDensity β Λ σ η ∂reference N Λ) =
      ∫ η, H η ∂(patternLaw β Λ (fun i => (σ i).val)).toMeasure := by
  rw [integral_patternLaw]
  simp only [conditionalDensity, ← mul_div_assoc, integral_div]
  rfl

theorem patternLaw_comparison (hβ : |β| ≤ 1/1000) {y : Site}
    (σ τ : SpinConfiguration N) (H : C(Pattern N {y},ℝ))
    {c w : ℝ} (hb : ∀ η, ‖H η - c‖ ≤ w) (hw : 0 ≤ w) :
    ‖(∫ η, H η ∂(patternLaw β {y} (fun i => (σ i).val)).toMeasure) -
      (∫ η, H η ∂(patternLaw β {y} (fun i => (τ i).val)).toMeasure)‖ ≤ w/32 := by
  let D (ρ : SpinConfiguration N) := fun η => (H η - c) * conditionalDensity β {y} ρ η
  have hi (ρ) : Integrable (D ρ) (reference N {y}) := by
    have hd : Continuous (conditionalDensity β {y} ρ) :=
      (continuous_conditionalDensity N {y}).comp ((continuous_const (y := (β,ρ))).prodMk continuous_id)
    exact ((H.continuous.sub continuous_const).mul hd).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (ρ : SpinConfiguration N) : (∫ η, D ρ η ∂reference N {y}) =
      (∫ η, H η ∂(patternLaw β {y} (fun i => (ρ i).val)).toMeasure) - c := by
    rw [show D ρ = fun η => (H η - c) * conditionalDensity β {y} ρ η from rfl,
      integral_against_density β ρ (fun η => H η - c),
      integral_sub (H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_const _)]
    simp
  have hpoint (η) : ‖D σ η - D τ η‖ ≤ w/32 := by
    dsimp only [D]
    rw [← mul_sub,norm_mul,div_eq_mul_one_div]
    exact mul_le_mul (hb η) (singleton_density_diff hβ y σ τ η) (norm_nonneg _) hw
  have ht := norm_integral_le_of_norm_le_const (μ := reference N {y})
    (f := fun η => D σ η - D τ η) (Eventually.of_forall hpoint)
  rwa [integral_sub (hi _) (hi _),he,he,sub_sub_sub_cancel_right,probReal_univ,mul_one] at ht

theorem weight_eq_of_neighborhood {σ τ : SpinConfiguration N}
    (h : ∀ i ∈ neighborhood Λ, σ i = τ i) (β : ℝ) (η : Pattern N Λ) :
    weight β Λ (fun i => (σ i).val) η = weight β Λ (fun i => (τ i).val) η := by
  have he (i) (hi : i ∈ neighborhood Λ) :
      fillRegion Λ σ η i = fillRegion Λ τ η i := by
    by_cases hm : i ∈ Λ <;> simp [fillRegion,hm,h i hi]
  rw [weight_fill,weight_fill]
  apply congrArg Real.exp
  apply congrArg (β * ·)
  apply Finset.sum_congr rfl
  intro e hm
  obtain ⟨ha,hb⟩ := endpoints_mem hm
  unfold target at hb
  rw [he _ ha,he _ hb]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
