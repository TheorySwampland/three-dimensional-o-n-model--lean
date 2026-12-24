module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Mass
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Modulus

/-! A symbol with a Newton coefficient passes this coefficient to the averages at
large scales. Two symbols of one lattice kernel have the same coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open Filter MeasureTheory SchwartzMap
open QuantumFieldTheory.SpinField.OrderedPhase
open scoped Topology

variable {K : Site → ℝ} {F F' : Momentum → ℂ}

theorem continuous_size : Continuous size := (PiLp.continuous_toLp 2 _).norm

theorem size_smul {c : ℝ} (hc : 0 ≤ c) (k : Momentum) : size (c • k) = c * size k :=
  (norm_smul c (WithLp.toLp 2 k : Space)).trans (by rw [Real.norm_of_nonneg hc]; rfl)

theorem tendsto_average_const {G : Momentum → ℂ} (hG : IntegrableOn G zone) {c : ℂ}
    (hl : Tendsto G (𝓝[≠] 0) (𝓝 c)) {ω : Space} (hω : ‖ω‖ = 1) {φ : 𝓢(Space, ℂ)}
    (hs : ∀ p, φ p ≠ 0 → ‖p - ω‖ < 1) :
    Tendsto (fun R : Scale => average R φ G) atTop (𝓝 (c * mass φ)) := by
  have hm : 0 ≤ mass φ := integral_nonneg fun _ => by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (mass φ + 1)
  have hη : 0 < η := by positivity
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hl η hη))
  filter_upwards [eventually_fits hω le_rfl hs,
    (tendsto_Ioi_atTop.mp tendsto_id).eventually (eventually_gt_atTop (4 * Real.pi / ρ))]
    with R hR hR'
  have hp : 0 < R.val := R.property
  have h := norm_average_sub_le hG hR (c := c) (ε := η) fun t _ ht => ?_
  · rw [dist_eq_norm]
    refine h.trans_lt ?_
    have he : η * (mass φ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have h₁ := hs _ ht
  have hn : WithLp.toLp 2 (R.val • t) ≠ (0 : Space) := by
    intro h0
    rw [h0, zero_sub, norm_neg, hω] at h₁
    exact lt_irrefl _ h₁
  have h₂ : R.val * size t < 2 := by
    rw [← size_smul hp.le]
    have := norm_le_norm_add_norm_sub' (WithLp.toLp 2 (R.val • t)) ω
    unfold size
    linarith
  have hz : t ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have hπ := Real.pi_pos
  rw [← dist_eq_norm]
  refine le_of_lt (hb ?_ (smul_ne_zero (show 2 * Real.pi ≠ 0 by positivity) hz))
  rw [dist_zero_right]
  have h₃ : ‖(2 * Real.pi) • t‖ ≤ 2 * Real.pi * size t := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (size_nonneg t)).mpr
      (abs_le_size t)) (by positivity)
  refine h₃.trans_lt ?_
  have h₄ : 4 * Real.pi < R.val * ρ := (div_lt_iff₀ hρ).mp hR'
  refine lt_of_mul_lt_mul_left ?_ hp.le
  nlinarith

/-- The Newton coefficient is determined by the kernel. No regularity of the
symbol beyond its limit is used. -/
theorem coefficient_unique (h : HasSymbol K 0 F) (h' : HasSymbol K 0 F') {c c' : ℂ}
    (hl : Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 c))
    (hl' : Tendsto (fun k => momentumSq k * F' k) (𝓝[≠] 0) (𝓝 c')) : c = c' := by
  let ω : Space := EuclideanSpace.single 0 1
  have hω : ‖ω‖ = 1 := by simp [ω]
  obtain ⟨φ, hφ, hs⟩ := exists_profile ω one_pos
  have ht := tendsto_average_const (integrableOn_weighted h.1) hl hω hs
  have ht' := tendsto_average_const (integrableOn_weighted h'.1) hl' hω hs
  have he := tendsto_nhds_unique_of_eventuallyEq ht ht'
    ((eventually_fits hω le_rfl hs).mono fun R hR => average_unique h h' hR)
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hφ.ne') he

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
