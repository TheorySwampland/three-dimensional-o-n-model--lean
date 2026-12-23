module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow.Definition
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Limit measures of site weights and of the first mark. An ordered reading with at least one mark is the integral of its later part against one finite measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {ι : Type*} {𝒰 : Ultrafilter ι} {M : ι → Medium} {G f h κ κ₀ φ ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ : ℝ} {l m : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {C : ℝ≥0∞}

/-- Measures of bounded mass on one ball have a limit along an ultrafilter. -/
theorem ball_limit {μ : ι → Measure Space} (hC : C ≠ ⊤) (hμ : ∀ᶠ i in 𝒰, μ i Set.univ ≤ C)
    (hs : ∀ i, μ i (Metric.closedBall 0 ρ)ᶜ = 0) : ∃ k : Measure Space, IsFiniteMeasure k ∧
      k Set.univ ≤ C ∧ k (Metric.closedBall 0 ρ)ᶜ = 0 ∧ ∀ ψ, Window ψ ρ →
        Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ i) 𝒰 (𝓝 (∫⁻ x, ENNReal.ofReal (ψ x) ∂k)) := by
  classical
  let m : ι → FiniteMeasure Space := fun i => if h : μ i Set.univ < ⊤ then ⟨μ i,⟨h⟩⟩ else 0
  have he : ∀ᶠ i in 𝒰, ((m i : FiniteMeasure Space) : Measure Space) = μ i := by
    filter_upwards [hμ] with i hi
    have h : μ i Set.univ < ⊤ := hi.trans_lt hC.lt_top
    have hd : m i = ⟨μ i,⟨h⟩⟩ := dite_eq_left h
    rw [hd]
    rfl
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := Space)
    (K := fun _ : ℕ => Metric.closedBall 0 ρ) C.toNNReal (u := fun _ => 0) tendsto_const_nhds
    (fun _ => isCompact_closedBall 0 _) (.inl inferInstance)
  have hm : ∀ᶠ i in (𝒰 : Filter ι), m i ∈ {μ : FiniteMeasure Space | μ.mass ≤ C.toNNReal ∧
      ∀ _ : ℕ, μ (Metric.closedBall 0 ρ)ᶜ ≤ 0} := by
    filter_upwards [hμ,he] with i h₁ h₂
    constructor
    · rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,h₂,ENNReal.coe_toNNReal hC]
      exact h₁
    · intro _
      rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,h₂,hs i,ENNReal.coe_zero]
  obtain ⟨r,hr₁,hr⟩ := hc.ultrafilter_le_nhds' (𝒰.map m) hm
  have ht : Tendsto m 𝒰 (𝓝 r) := hr
  have hb := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht
  refine ⟨r,inferInstance,?_,?_,fun ψ hψ => ?_⟩
  · rw [← FiniteMeasure.ennreal_mass,← ENNReal.coe_toNNReal hC]
    exact ENNReal.coe_le_coe.mpr hr₁.1
  · rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast le_antisymm (hr₁.2 0) zero_le
  · obtain ⟨B,hB,hb'⟩ := Window.bounded hψ
    let g : Space →ᵇ ℝ := .ofNormedAddCommGroup ψ hψ.continuous B fun x => by
      rw [Real.norm_of_nonneg (hψ.nonneg x)]
      exact hb' x
    have hg (μ : Measure Space) [IsFiniteMeasure μ] : ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ =
        ENNReal.ofReal (∫ x, g x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (g.integrable μ) (.of_forall hψ.nonneg)).symm
    rw [hg]
    refine (ENNReal.tendsto_ofReal (hb g)).congr' ?_
    filter_upwards [he] with i hi
    rw [← hg,hi]

/-- Weights on the sites with bounded total have a limit measure on every ball. -/
theorem site_limit (p : ∀ i, (M i).I → ℝ≥0∞) (hC : C ≠ ⊤) (hs : s < ρ) (hp : ∀ᶠ i in 𝒰,
      ∑ y, ENNReal.ofReal (cut s ρ ((M i).place y) / (M i).volume) * p i y ≤ C) :
    ∃ k : Measure Space, IsFiniteMeasure k ∧ k Set.univ ≤ C ∧ k (Metric.closedBall 0 ρ)ᶜ = 0 ∧
      ∀ ψ, Window ψ s → Tendsto (fun i =>
        ∑ y, ENNReal.ofReal (ψ ((M i).place y) / (M i).volume) * p i y) 𝒰
          (𝓝 (∫⁻ x, ENNReal.ofReal (ψ x) ∂k)) := by
  let c (i : ι) (y : (M i).I) := ENNReal.ofReal (cut s ρ ((M i).place y) / (M i).volume) * p i y
  let μ (i : ι) : Measure Space := ∑ y, c i y • Measure.dirac ((M i).place y)
  have hint (i : ι) {F : Space → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ x, F x ∂μ i = ∑ y, c i y * F ((M i).place y) := by
    simp only [μ]
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun y _ => by rw [lintegral_smul_measure,lintegral_dirac' _ hF,smul_eq_mul]
  have hset (i : ι) {A : Set Space} (hA : MeasurableSet A) :
      μ i A = ∑ y, c i y * A.indicator 1 ((M i).place y) := by
    rw [← lintegral_indicator_one hA]
    exact hint i (measurable_one.indicator hA)
  obtain ⟨k,hk,hk₁,hk₂,hk₃⟩ := ball_limit (𝒰 := 𝒰) (μ := μ) (ρ := ρ) hC (hp.mono fun i hi => by
      rw [hset i MeasurableSet.univ]
      simpa only [Set.indicator_univ,Pi.one_apply,mul_one] using hi) fun i => by
    rw [hset i measurableSet_closedBall.compl]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : ‖(M i).place y‖ ≤ ρ
    · rw [Set.indicator_of_notMem (by simpa using hy),mul_zero]
    · simp only [c]
      rw [cut_zero hs (not_le.mp hy).le,zero_div,ENNReal.ofReal_zero,zero_mul,zero_mul]
  refine ⟨k,hk,hk₁,hk₂,fun ψ hψ => (hk₃ ψ (Window.mono hψ hs.le)).congr fun i => ?_⟩
  rw [hint i hψ.continuous.measurable.ennreal_ofReal]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : ‖(M i).place y‖ ≤ s
  · simp only [c]
    have hV := (M i).volume_pos
    rw [cut_one hs hy,mul_right_comm,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  · rw [hψ.outside _ (not_le.mp hy),ENNReal.ofReal_zero,mul_zero,zero_div,ENNReal.ofReal_zero,
      zero_mul]

open Long.Cone.Flow (ordered)

/-- The later part of a chain in terms of potentials. -/
theorem tail_wave (G : Space → ℝ) (α : ℝ) (l : List (Space → ℝ)) (f : Space → ℝ) (x : Space) :
    Flow.tail (fun x => α * G x) l f x = α^(l.length+1) * pot G (wave G l f) x := by
  induction l generalizing x with
  | nil =>
    simp only [Flow.tail,List.length_nil,zero_add,pow_one,wave,List.foldr_nil,pot,mul_assoc]
    exact integral_const_mul ..
  | cons φ l ih =>
    simp only [Flow.tail,ih,List.length_cons]
    change _ = _ * ∫ y, G (x-y) * (φ y * pot G (wave G l f) y)
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)

/-- All ordered readings with at least one mark are integrals against one measure of the first
mark. -/
theorem Start.carried (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 < α) (hκ : Base κ ρ₁) (h₀ : ρ₀ < ρ₁) (h₂ : ρ₁ < ρ) :
    ∃ k : Measure Space, IsFiniteMeasure k ∧ ∀ φ l f, Window φ ρ₀ → Windows l ρ₀ → Window f ρ₀ →
      Tendsto (fun i => (M i).read (σ i) (φ :: l) f) 𝒰
        (𝓝 (ENNReal.ofReal (ordered (fun x => α * G x) k (φ :: l) f))) := by
  have hκ' := hκ.mono h₂.le
  have k₁ : ρ₀ < ρ := h₀.trans h₂
  obtain ⟨C,hC,hc⟩ := hσ.bounded [cut ρ₀ ρ] κ (.single (cut_window k₁)) hκ'.window
  obtain ⟨k,hk,_,hk₂,hk₃⟩ := site_limit (𝒰 := 𝒰) (fun i => (M i).drag (σ i) κ) hC k₁
    (hc.mono fun i hi => by rwa [(M i).read_drag (σ i) (cut_nonneg _ _) hκ.window.nonneg] at hi)
  obtain ⟨c,hc₀,hcl⟩ := hG.pot_lower hκ.window hκ.mass ρ
  have hcont : Continuous fun x => 1/(α * pot G κ x) :=
    continuous_const.div (continuous_const.mul (hG.pot_continuous hκ.window.continuous
      (Window.compact hκ.window))) fun x => (mul_pos hα (hκ.pot_pos hG x)).ne'
  let d (x : Space) : ℝ≥0∞ := ENNReal.ofReal (1/(α * pot G κ x))
  have hd : Measurable d := hcont.measurable.ennreal_ofReal
  refine ⟨k.withDensity d,⟨?_⟩,fun φ l f hφ hl hf => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hle : ∫⁻ x, d x ∂k ≤ ∫⁻ _, ENNReal.ofReal (1/(α*c)) ∂k := by
      refine lintegral_mono_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hk₂] with x hx
      refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
      exact mul_le_mul_of_nonneg_left (hcl x (by simpa using hx)) hα.le
    refine hle.trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top k _)
  · have hw := hG.wave_window hl hf
    have hφw := hG.step_window hφ hw
    have hr := hκ.ratio_window hG (Window.mono hφw h₀.le)
    have hr₀ : Window (ratio G κ fun x => φ x * pot G (wave G l f) x) ρ₀ :=
      ⟨hr.continuous,hr.nonneg,fun x hx => by rw [ratio,hφw.outside x hx,zero_div]⟩
    have hlev := hσ.level H hG hα.le hκ hφ hl hf h₀ h₂
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (α^l.length)) (hk₃ _ hr₀)
      (.inr ENNReal.ofReal_ne_top)
    simp only [← fun i => (M i).read_drag (σ i) hr₀.nonneg hκ.window.nonneg] at ht
    obtain ⟨B,hB,hb⟩ := Window.bounded hr₀
    have hi : Integrable (ratio G κ fun x => φ x * pot G (wave G l f) x) k :=
      (integrable_const B).mono' hr₀.continuous.measurable.aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (hr₀.nonneg x)]
        exact hb x)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hr₀.nonneg),
      ← ENNReal.ofReal_mul (by positivity)] at ht
    have he : ordered (fun x => α * G x) (k.withDensity d) (φ :: l) f =
        α^l.length * ∫ x, ratio G κ (fun x => φ x * pot G (wave G l f) x) x ∂k := by
      rw [ordered,integral_withDensity_eq_integral_toReal_smul hd
        (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hp := hκ.pot_pos hG x
      simp only [d,tail_wave,smul_eq_mul,ratio]
      rw [ENNReal.toReal_ofReal (by positivity)]
      field_simp
      ring
    rw [he]
    exact hlev.1.tendsto ENNReal.ofReal_ne_top hlev.2 ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
