module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeAverage
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Spatial averages of a local observable against a smooth density converge in mean
square to the integral of the density times the mean of the observable. The density
may move with the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The normalized sum of the translates of an observable against a density. -/
def average (r : Scale) (ψ : RealTest) (h : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) : ℝ :=
  (r.val⁻¹)^3 * ∑' x : Site, ψ (samplePoint r x) * h (fun z => σ (x + z))

theorem average_eq_sum {r : Scale} {ψ : RealTest} {S : Finset Site}
    (hS : ∀ x, ψ (samplePoint r x) ≠ 0 → x ∈ S) (h : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) :
    average r ψ h σ = ∑ x ∈ S, (r.val⁻¹)^3 * ψ (samplePoint r x) * h (fun z => σ (x + z)) := by
  rw [average, tsum_eq_sum (s := S), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  · intro x hx
    by_contra hn
    exact hx (hS x (left_ne_zero_of_mul hn))

theorem exists_sample_sites {ψ : RealTest} (hψ : HasCompactSupport (⇑ψ)) (r : Scale) :
    ∃ S : Finset Site, ∀ x, ψ (samplePoint r x) ≠ 0 → x ∈ S := by
  obtain ⟨n,hn⟩ := exists_sample_box r ψ hψ
  exact ⟨box n, fun x hx => by
    by_contra h
    exact hx (hn x h)⟩

theorem continuous_average {ψ : RealTest} (hψ : HasCompactSupport (⇑ψ)) (r : Scale)
    (h : C(SpinConfiguration N, ℝ)) : Continuous (average r ψ h) := by
  obtain ⟨S,hS⟩ := exists_sample_sites hψ r
  rw [show average r ψ h = _ from funext (average_eq_sum hS h)]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (h.continuous.comp (by fun_prop))

theorem sum_weight_le {r : Scale} (hr : 1 ≤ r.val) (ψ : RealTest) (S : Finset Site) :
    ∑ x ∈ S, |(r.val⁻¹)^3 * ψ (samplePoint r x)| ≤ sampleConstant * sampleNorm ψ := by
  have hp : (0:ℝ) < r.val := r.property
  simp only [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hp) 3)]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_abs_sample_le hr ψ S) (by positivity)).trans_eq ?_
  field_simp

theorem abs_tsum_weight_le {r : Scale} (hr : 1 ≤ r.val) (ψ : RealTest) :
    |∑' x : Site, (r.val⁻¹)^3 * ψ (samplePoint r x)| ≤ sampleConstant * sampleNorm ψ := by
  have hs : Summable fun x : Site => |(r.val⁻¹)^3 * ψ (samplePoint r x)| := by
    simp only [abs_mul]
    exact (summable_abs_sample r ψ).mul_left _
  have h : ‖∑' x : Site, (r.val⁻¹)^3 * ψ (samplePoint r x)‖ ≤
      ∑' x : Site, |(r.val⁻¹)^3 * ψ (samplePoint r x)| := norm_tsum_le_tsum_norm hs
  exact h.trans (hs.tsum_le_of_sum_le fun S => sum_weight_le hr ψ S)

/-- Riemann sums of densities which converge in the sampling seminorm. -/
theorem tendsto_sample_moving {ψ : Scale → RealTest} {φ : RealTest}
    (h0 : Tendsto (fun r => sampleNorm (ψ r - φ)) atTop (𝓝 0)) :
    Tendsto (fun r => ∑' x : Site, (r.val⁻¹)^3 * ψ r (samplePoint r x)) atTop
      (𝓝 (∫ y, φ y)) := by
  have h1 : Tendsto (fun r : Scale => ∑' x : Site, (r.val⁻¹)^3 * φ (samplePoint r x)) atTop
      (𝓝 (∫ y, φ y)) := tendsto_of_seq_tendsto fun R hR => tendsto_sample_tsum hR φ
  have h2 : Tendsto (fun r : Scale => ∑' x : Site, (r.val⁻¹)^3 * (ψ r - φ) (samplePoint r x)) atTop
      (𝓝 0) := by
    have hb := h0.const_mul sampleConstant
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale)] with r hr
    exact abs_tsum_weight_le hr _
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun r => ?_
  have hs (f : RealTest) : Summable fun x : Site => (r.val⁻¹)^3 * f (samplePoint r x) :=
    (summable_abs_sample r f).of_abs.mul_left _
  rw [← (hs _).tsum_add (hs _)]
  refine tsum_congr fun x => ?_
  rw [sub_apply]
  ring

/-- Convergence in mean square of the averages of a local observable. -/
theorem tendsto_average (hr : IsReflectionPositiveState ν.toMeasure)
    (h : C(SpinConfiguration N, ℝ)) {B : Set Site} (hB : B.Finite) (hd : DependsOn h B)
    {ψ : Scale → RealTest} {φ : RealTest} (hψ : ∀ r, HasCompactSupport (⇑(ψ r)))
    (h0 : Tendsto (fun r => sampleNorm (ψ r - φ)) atTop (𝓝 0)) :
    Tendsto (fun r => ∫ σ, (average r (ψ r) h σ -
      (∫ y, φ y) * ∫ τ, h τ ∂ν.toMeasure) ^ 2 ∂ν.toMeasure) atTop (𝓝 0) := by
  set m := ∫ τ, h τ ∂ν.toMeasure
  let I (r : Scale) : ℝ := ∑' x : Site, (r.val⁻¹)^3 * ψ r (samplePoint r x)
  let D : ℝ := sampleConstant * (sampleNorm φ + 1)
  have hc0 := sampleConstant_pos
  have hD : 0 ≤ D := mul_nonneg hc0.le (add_nonneg (apply_nonneg _ _) zero_le_one)
  have hn : ∀ᶠ r in atTop, sampleNorm (ψ r) ≤ sampleNorm φ + 1 := by
    filter_upwards [h0.eventually_le_const zero_lt_one] with r hr
    have h1 := map_add_le_add sampleNorm (ψ r - φ) φ
    rw [sub_add_cancel] at h1
    linarith only [h1, hr]
  have hI : Tendsto (fun r => 2 * ((I r - ∫ y, φ y) * m) ^ 2) atTop (𝓝 0) := by
    have h1 := ((((tendsto_sample_moving h0).sub_const (∫ y, φ y)).mul_const m).pow 2).const_mul 2
    rw [sub_self, zero_mul, zero_pow two_ne_zero, mul_zero] at h1
    exact h1
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun r =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), fun ε hε => ?_⟩
  obtain ⟨K,hK,H⟩ := weighted_sq_le hr h hB hd (ε := ε / (8 * (D^2 + 1))) (by positivity)
  have hW : Tendsto (fun r : Scale => 2 * (K * ((r.val⁻¹)^3 * (sampleNorm φ + 1)) * D)) atTop
      (𝓝 0) := by
    have h1 := ((((tendsto_inv_scale.pow 3).mul_const (sampleNorm φ + 1)).const_mul K).mul_const
      D).const_mul 2
    simpa using h1
  filter_upwards [hn, eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale),
    hI.eventually_lt_const (show (0:ℝ) < ε/4 by positivity),
    hW.eventually_lt_const (show (0:ℝ) < ε/4 by positivity)] with r h1 h2 h3 h4
  obtain ⟨S,hS⟩ := exists_sample_sites (hψ r) r
  have hp : (0:ℝ) < r.val := r.property
  let w (x : Site) : ℝ := (r.val⁻¹)^3 * ψ r (samplePoint r x)
  have hw : ∑ x ∈ S, |w x| ≤ D :=
    (sum_weight_le h2 (ψ r) S).trans (mul_le_mul_of_nonneg_left h1 hc0.le)
  have hW' (x : Site) : |w x| ≤ (r.val⁻¹)^3 * (sampleNorm φ + 1) := by
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hp) 3)]
    exact mul_le_mul_of_nonneg_left ((abs_le_sampleNorm _ _).trans h1) (by positivity)
  have hIS : I r = ∑ x ∈ S, w x := tsum_eq_sum fun x hx => by
    by_contra hne
    exact hx (hS x (right_ne_zero_of_mul hne))
  let Z (σ : SpinConfiguration N) : ℝ := ∑ x ∈ S, w x * (h (fun z => σ (x + z)) - m)
  have hZ : Continuous Z := continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((h.continuous.comp (by fun_prop)).sub continuous_const)
  have he (σ : SpinConfiguration N) : average r (ψ r) h σ - (∫ y, φ y) * m =
      Z σ + (I r - ∫ y, φ y) * m := by
    rw [average_eq_sum hS, hIS]
    simp only [Z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w]
    ring
  have h5 := H S w _ hW'
  have h6 : (∫ σ, (average r (ψ r) h σ - (∫ y, φ y) * m) ^ 2 ∂ν.toMeasure) ≤
      2 * (∫ σ, Z σ ^ 2 ∂ν.toMeasure) + 2 * ((I r - ∫ y, φ y) * m) ^ 2 := by
    have hi : Integrable (fun σ => 2 * Z σ ^ 2) ν.toMeasure :=
      Twist.integrable (continuous_const.mul (hZ.pow 2))
    have h7 : (∫ σ, (2 * Z σ ^ 2 + 2 * ((I r - ∫ y, φ y) * m) ^ 2) ∂ν.toMeasure) =
        2 * (∫ σ, Z σ ^ 2 ∂ν.toMeasure) + 2 * ((I r - ∫ y, φ y) * m) ^ 2 := by
      rw [integral_add hi (integrable_const _), integral_const_mul]
      simp
    rw [← h7]
    simp only [he]
    refine integral_mono (Twist.integrable ((hZ.add continuous_const).pow 2))
      (hi.add (integrable_const _)) fun σ => ?_
    nlinarith only [sq_nonneg (Z σ - (I r - ∫ y, φ y) * m)]
  have hs0 : 0 ≤ ∑ x ∈ S, |w x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h7 : ε / (8 * (D^2 + 1)) * (∑ x ∈ S, |w x|) ^ 2 ≤ ε / 8 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hw 2) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε]
  have h8 := mul_le_mul_of_nonneg_left hw (mul_nonneg hK ((abs_nonneg _).trans (hW' 0)))
  change (∫ σ, Z σ ^ 2 ∂ν.toMeasure) ≤ _ at h5
  linarith only [h3, h4, h5, h6, h7, h8, hε]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
