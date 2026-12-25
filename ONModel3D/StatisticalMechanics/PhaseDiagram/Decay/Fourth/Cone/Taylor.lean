module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Passage

/-! The second order expansion of a mean with an exponential source, and the
vanishing of odd moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric rotate)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean of the real part of `F` under the source `t * S`. -/
def source (ν : ProbabilityMeasure (SpinConfiguration N)) (F S : SpinConfiguration N → ℂ)
    (t : ℝ) : ℝ := ∫ σ, (F σ * Complex.exp (t * S σ)).re ∂ν.toMeasure

theorem source_bound {F S : SpinConfiguration N → ℂ} (hF : Continuous F) (hS : Continuous S) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      |source ν F S t - (∫ σ, (F σ).re ∂ν.toMeasure) - t * (∫ σ, (F σ * S σ).re ∂ν.toMeasure) -
        t^2 * ((∫ σ, (F σ * S σ^2).re ∂ν.toMeasure)/2)| ≤ C * t^3 := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  refine ⟨K * (M^3 * Real.exp M),fun t h0 h1 => ?_⟩
  have hi {G : SpinConfiguration N → ℂ} (hG : Continuous G) :
      Integrable (fun σ => (G σ).re) ν.toMeasure := integrable (Complex.continuous_re.comp hG)
  have c0 : Continuous fun σ => F σ * Complex.exp (t * S σ) :=
    hF.mul (continuous_const.mul hS).cexp
  have e : source ν F S t - (∫ σ, (F σ).re ∂ν.toMeasure) -
      t * (∫ σ, (F σ * S σ).re ∂ν.toMeasure) -
        t^2 * ((∫ σ, (F σ * S σ^2).re ∂ν.toMeasure)/2) =
      ∫ σ, (F σ * (Complex.exp (t * S σ) -
        ∑ m ∈ Finset.range 3, ((t:ℂ) * S σ)^m / m.factorial)).re ∂ν.toMeasure := by
    have hp (σ : SpinConfiguration N) : (F σ * (Complex.exp (t * S σ) -
        ∑ m ∈ Finset.range 3, ((t:ℂ) * S σ)^m / m.factorial)).re =
        (F σ * Complex.exp (t * S σ)).re - (F σ).re - t * (F σ * S σ).re -
          t^2/2 * (F σ * S σ^2).re := by
      have hh : F σ * (Complex.exp (t * S σ) -
          ∑ m ∈ Finset.range 3, ((t:ℂ) * S σ)^m / m.factorial) =
          F σ * Complex.exp (t * S σ) - F σ - (t:ℂ) * (F σ * S σ) -
            ((t^2/2 : ℝ) : ℂ) * (F σ * S σ^2) := by
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial]
        push_cast
        ring
      rw [hh,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    have c1 : Continuous fun σ => F σ * S σ := hF.mul hS
    have c2 : Continuous fun σ => F σ * S σ^2 := hF.mul (hS.pow 2)
    have i1 : Integrable (fun σ => (F σ * Complex.exp (t * S σ)).re - (F σ).re) ν.toMeasure :=
      (hi c0).sub (hi hF)
    have i2 : Integrable (fun σ => (F σ * Complex.exp (t * S σ)).re - (F σ).re -
      t * (F σ * S σ).re) ν.toMeasure := i1.sub ((hi c1).const_mul t)
    simp only [hp]
    rw [integral_sub i2 ((hi c2).const_mul _),integral_sub i1 ((hi c1).const_mul t),
      integral_sub (hi c0) (hi hF),integral_const_mul,integral_const_mul,source]
    ring
  rw [e,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (C := K * (M^3 * Real.exp M) * t^3)
    (.of_forall fun σ => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  have h2 := hM σ (Set.mem_univ _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans h2
  have hts : ‖(t:ℂ) * S σ‖ ≤ t * M := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h0.le]
    exact mul_le_mul_of_nonneg_left h2 h0.le
  refine (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le ?_)
  rw [mul_assoc]
  refine mul_le_mul (hK σ (Set.mem_univ _)) ((Complex.norm_exp_sub_sum_le_norm_mul_exp _ 3).trans ?_)
    (norm_nonneg _) ((norm_nonneg _).trans (hK σ (Set.mem_univ _)))
  calc ‖(t:ℂ) * S σ‖^3 * Real.exp ‖(t:ℂ) * S σ‖ ≤ (t*M)^3 * Real.exp M := by
        gcongr
        exact hts.trans (mul_le_of_le_one_left hM0 h1)
    _ = M^3 * Real.exp M * t^3 := by ring

section
variable {F S : SpinConfiguration N → ℂ} (hF : Continuous F) (hS : Continuous S)
include hF hS

theorem source_two (h0 : ∫ σ, (F σ).re ∂ν.toMeasure = 0)
    (h1 : ∫ σ, (F σ * S σ).re ∂ν.toMeasure = 0) :
    Tendsto (fun t => source ν F S t / t^2) (𝓝[>] 0)
      (𝓝 ((∫ σ, (F σ * S σ^2).re ∂ν.toMeasure)/2)) := by
  obtain ⟨C,hC⟩ := source_bound (ν := ν) hF hS
  have hz : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul C).tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ hz)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  have h := hC t ht.1 ht.2
  have hp : 0 < t^2 := pow_pos ht.1 2
  rw [h0,h1,mul_zero,sub_zero,sub_zero] at h
  rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h.trans_eq (by ring)

theorem source_one (h0 : ∫ σ, (F σ).re ∂ν.toMeasure = 0) :
    Tendsto (fun t => source ν F S t / t) (𝓝[>] 0) (𝓝 (∫ σ, (F σ * S σ).re ∂ν.toMeasure)) := by
  obtain ⟨C,hC⟩ := source_bound (ν := ν) hF hS
  let b := (∫ σ, (F σ * S σ^2).re ∂ν.toMeasure)/2
  have hz : Tendsto (fun t : ℝ => C * t^2 + |b| * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous fun t : ℝ => C * t^2 + |b| * t by fun_prop).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ hz)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  have h := hC t ht.1 ht.2
  have hp : 0 < t := ht.1
  rw [h0,sub_zero] at h
  rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h2 := (abs_add_le _ (t^2*b)).trans (add_le_add_left h |t^2*b|)
  rw [sub_add_cancel,abs_mul,abs_of_pos (pow_pos hp 2)] at h2
  exact h2.trans_eq (by ring)

end

theorem source_zero {S : SpinConfiguration N → ℂ} (hS : Continuous S) :
    Tendsto (source ν (fun _ => 1) S) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C,hC⟩ := source_bound (ν := ν) (F := fun _ => 1) continuous_const hS
  obtain ⟨a,ha⟩ : ∃ a, a = ∫ σ, ((1:ℂ) * S σ).re ∂ν.toMeasure := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = (∫ σ, ((1:ℂ) * S σ^2).re ∂ν.toMeasure)/2 := ⟨_,rfl⟩
  simp only [← ha,← hb] at hC
  have hz : Tendsto (fun t : ℝ => 1 + t*a + t^2*b + C * t^3) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Continuous fun t : ℝ => 1 + t*a + t^2*b + C * t^3 by fun_prop).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun t : ℝ => 1 + t*a + t^2*b - C * t^3) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Continuous fun t : ℝ => 1 + t*a + t^2*b - C * t^3 by fun_prop).tendsto
      0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw hz ?_ ?_ <;>
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  all_goals
    have h := abs_le.mp (hC t ht.1 ht.2)
    simp only [Complex.one_re,integral_const,probReal_univ,smul_eq_mul,mul_one] at h
    linarith [h.1,h.2]

/-- The value of a direction changes its sign with all spins. -/
theorem line_neg (i j : Fin N) (f g : Site →₀ ℝ) (σ : SpinConfiguration N) :
    line i j f g (rotate (LinearIsometryEquiv.neg ℝ) σ) = -line i j f g σ := by
  have h (k : Fin N) (w : Site →₀ ℝ) :
      field k w (rotate (LinearIsometryEquiv.neg ℝ) σ) = -field k w σ := by
    simp only [field,Finsupp.sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_neg _ _
  rw [line,line,h,h]
  push_cast
  ring

theorem odd_zero (hs : IsSpinSymmetric ν) {F : SpinConfiguration N → ℝ} (hF : Continuous F)
    (h : ∀ σ, F (rotate (LinearIsometryEquiv.neg ℝ) σ) = -F σ) : ∫ σ, F σ ∂ν.toMeasure = 0 := by
  have := hs.integral_rotate (LinearIsometryEquiv.neg ℝ) hF
  simp only [h,integral_neg] at this
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
