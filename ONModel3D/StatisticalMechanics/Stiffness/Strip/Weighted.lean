module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Sloped
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Slope
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Velocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The transport identity for the product of a function with integrable gradient and a
bounded function whose quadrant derivatives are integrable with the factor of both
amplitudes, continuity/balance.md, last part of the proof of (1). The cutoff near
the ends of the quadrants is removed, since the velocity vanishes there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Span (sway)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S Q : Finset Site} {d : Site → ℝ} {κ G : SpinConfiguration N → ℝ}
  {D K : Site → SpinConfiguration N → ℝ}

/-- A function which is continuous at inner angles is measurable. -/
theorem aestronglyMeasurable_of_inner (hpos : Span.IsPositive β E ν) {f : SpinConfiguration N → ℝ}
    (hf : ContinuousOn f (Span.inner E (S : Set Site))) :
    AEStronglyMeasurable f (shade E ν).toMeasure := by
  have h := hf.aestronglyMeasurable (μ := (shade E ν).toMeasure) (isOpen_inner E S).measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ((Span.ae_inner hpos _).mono fun _ h => h.1)] at h

/-- The norms of an integrable gradient are summable. -/
theorem HasGradient.summable_abs (h : HasGradient E ν G D) :
    Summable fun x => ∫ η, |D x η| ∂(shade E ν).toMeasure := by
  obtain ⟨S, G', D', hG, -, h2⟩ := h.approximate 1 one_pos
  have hi (x) := integrable_covered ν (hG.continuous_deriv x)
  have h3 : Summable fun x => (∫⁻ η, ‖D x η - D' x η‖ₑ ∂(shade E ν).toMeasure).toReal :=
    ENNReal.summable_toReal (h2.trans_lt ENNReal.one_lt_top).ne
  have h4 : Summable fun x => ∫ η, |D' x η| ∂(shade E ν).toMeasure :=
    summable_of_ne_finset_zero (s := S) fun x hx => by simp [hG.outside x hx]
  refine (h3.add h4).of_nonneg_of_le (fun x => integral_nonneg fun _ => abs_nonneg _) fun x => ?_
  have h5 := integral_norm_eq_lintegral_eNorm ((h.integrable.2 x).sub (hi x)).aestronglyMeasurable
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h5
  have hs : Integrable (fun η => |D x η - D' x η|) (shade E ν).toMeasure :=
    ((h.integrable.2 x).sub (hi x)).abs
  rw [← h5, ← integral_add hs (hi x).abs]
  refine integral_mono (h.integrable.2 x).abs (hs.add (hi x).abs) fun η => ?_
  have := abs_add_le (D x η - D' x η) (D' x η)
  rwa [sub_add_cancel] at this

/-- The transport identity with a weight. The velocity is at most the product of
the two amplitudes times Z. -/
theorem Sloped.transport (hβ : 0 ≤ β) (ht : Transports β E ν) (hpos : Span.IsPositive β E ν)
    (h : Sloped E S κ K) (hG : HasGradient E ν G D) {Z : Site → SpinConfiguration N → ℝ}
    (hZ : ∀ x ∈ S, ∀ᵐ η ∂(shade E ν).toMeasure, |velocity β 0 E Q d x η| ≤ sway E x η * Z x η)
    (h1 : ∀ x ∈ S, Integrable (fun η => Z x η * G η) (shade E ν).toMeasure)
    (h2 : ∀ x ∈ S, Integrable (fun η => Z x η * (sway E x η * K x η) * G η) (shade E ν).toMeasure) :
    Summable (fun x => ∫ η, velocity β 0 E Q d x η * (κ η * D x η) ∂(shade E ν).toMeasure) ∧
      ∑' x, ∫ η, velocity β 0 E Q d x η * (κ η * D x η) ∂(shade E ν).toMeasure +
        ∑ x ∈ S, ∫ η, velocity β 0 E Q d x η * (K x η * G η) ∂(shade E ν).toMeasure =
          ∫ σ, κ (cover E σ) * (G (cover E σ) * ∑ y ∈ Q, d y * ⟪E.q - E.p, (σ y).val⟫_ℝ)
            ∂ν.toMeasure := by
  let μ := (shade E ν).toMeasure
  let v := velocity β 0 E Q d
  let V := ∑ y ∈ Q, |d y|
  have hv (x) (η) : |v x η| ≤ V := abs_velocity_le hβ le_rfl E Q d x η
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hvm (x) : Measurable (v x) := measurable_velocity hβ le_rfl E Q d x
  have hsum := HasGradient.summable_abs hG
  have hin := Span.ae_inner hpos (S : Set Site)
  have hcov := Walk.ae_shade_covered E ν
  obtain ⟨M, hM, hfence⟩ := exists_fence_bound E
  let δ (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have hδ (n) : 0 < δ n := by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hKm (x) : AEStronglyMeasurable (K x) μ := aestronglyMeasurable_of_inner hpos (h.continuous_deriv x)
  have hGm := hG.measurable
  have hfm (n) := (continuous_fence E S (δ n)).measurable
  have hfsm (n) (x) := (continuous_fenceSlope E S (δ n) x).measurable
  -- thin cutoffs do nothing at inner angles
  have hthin : ∀ᵐ η ∂μ, ∀ᶠ n in atTop, ∀ x, fence E S (δ n) η = 1 ∧ fenceSlope E S (δ n) x η = 0 := by
    filter_upwards [hin] with η hη
    have h3 : ∀ᶠ n in atTop, ∀ k ∈ S, 2 * δ n < cross E k η := by
      rw [Finset.eventually_all]
      intro k hk
      have h4 : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by simpa using hδ0.const_mul 2
      exact h4.eventually_lt_const (mul_pos (hη.1 k hk).1 (hη.1 k hk).2)
    filter_upwards [h3] with n hn x
    exact fence_one (hδ n) hn x
  -- the three parts
  let A (n : ℕ) (x : Site) : ℝ := ∫ η, v x η * (fence E S (δ n) η * κ η * D x η) ∂μ
  let B (n : ℕ) (x : Site) : ℝ := ∫ η, v x η * (fence E S (δ n) η * K x η * G η) ∂μ
  let C (n : ℕ) (x : Site) : ℝ := ∫ η, v x η * (fenceSlope E S (δ n) x η * κ η * G η) ∂μ
  have hf1 (n) (η) : |fence E S (δ n) η| ≤ 1 := by
    rw [abs_of_nonneg (fence_mem E S (δ n) η).1]
    exact (fence_mem E S (δ n) η).2
  have hAb (n) (x) (η) : ‖v x η * (fence E S (δ n) η * κ η * D x η)‖ ≤ V * |D x η| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    refine mul_le_mul (hv x η) (mul_le_of_le_one_left (abs_nonneg _) ?_) (by positivity) hV
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 n η)).trans (h.bound η)
  have hAm (n) (x) : AEStronglyMeasurable (fun η => v x η * (fence E S (δ n) η * κ η * D x η)) μ :=
    (hvm x).aestronglyMeasurable.mul
      (((hfm n).mul h.measurable).aestronglyMeasurable.mul (hG.measurable_deriv x))
  have hAi (n) (x) : Integrable (fun η => v x η * (fence E S (δ n) η * κ η * D x η)) μ :=
    ((hG.integrable.2 x).abs.const_mul V).mono' (hAm n x) (.of_forall (hAb n x))
  have hBb (n) (x) (hx : x ∈ S) : ∀ᵐ η ∂μ, ‖v x η * (fence E S (δ n) η * K x η * G η)‖ ≤
      |Z x η * (sway E x η * K x η) * G η| := by
    filter_upwards [hZ x hx] with η hη
    have e : |v x η * (fence E S (δ n) η * K x η * G η)| =
        |fence E S (δ n) η| * (|v x η| * |K x η| * |G η|) := by
      simp only [abs_mul]
      ring
    rw [Real.norm_eq_abs, e]
    refine (mul_le_of_le_one_left (by positivity) (hf1 n η)).trans ?_
    have h5 : |v x η| ≤ |sway E x η * Z x η| := hη.trans (le_abs_self _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (abs_nonneg _))
      (abs_nonneg _)).trans_eq ?_
    simp only [abs_mul]
    ring
  have hBm (n) (x) : AEStronglyMeasurable (fun η => v x η * (fence E S (δ n) η * K x η * G η)) μ :=
    (hvm x).aestronglyMeasurable.mul (((hfm n).aestronglyMeasurable.mul (hKm x)).mul hGm)
  have hCb (n) (x) (hx : x ∈ S) : ∀ᵐ η ∂μ, ‖v x η * (fenceSlope E S (δ n) x η * κ η * G η)‖ ≤
      M * |Z x η * G η| := by
    filter_upwards [hZ x hx, hcov] with η hη hc
    have h5 : |v x η| ≤ |sway E x η * Z x η| := hη.trans (le_abs_self _)
    have h6 := hfence S (δ n) (hδ n) x η hc
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |v x η| * (|fenceSlope E S (δ n) x η| * |κ η| * |G η|)
        ≤ |sway E x η * Z x η| * (|fenceSlope E S (δ n) x η| * 1 * |G η|) := by
          gcongr
          exact h.bound η
      _ = |sway E x η * fenceSlope E S (δ n) x η| * |Z x η * G η| := by
          simp only [abs_mul]
          ring
      _ ≤ M * |Z x η * G η| := mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
  have hCm (n) (x) : AEStronglyMeasurable (fun η => v x η * (fenceSlope E S (δ n) x η * κ η * G η)) μ :=
    (hvm x).aestronglyMeasurable.mul (((hfsm n x).mul h.measurable).aestronglyMeasurable.mul hGm)
  have hBi (n) (x) (hx : x ∈ S) := (h2 x hx).abs.mono' (hBm n x) (hBb n x hx)
  have hCi (n) (x) (hx : x ∈ S) := ((h1 x hx).abs.const_mul M).mono' (hCm n x) (hCb n x hx)
  -- the limits
  have hAsum : Summable fun x => V * ∫ η, |D x η| ∂μ := hsum.mul_left V
  have hAle (n) (x) : ‖A n x‖ ≤ V * ∫ η, |D x η| ∂μ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hG.integrable.2 x).abs.const_mul V) (.of_forall (hAb n x))
  have hAlim : Tendsto (fun n => ∑' x, A n x) atTop (𝓝 (∑' x, ∫ η, v x η * (κ η * D x η) ∂μ)) := by
    refine tendsto_tsum_of_dominated_convergence hAsum (fun x => ?_) (.of_forall fun n x => hAle n x)
    refine tendsto_integral_of_dominated_convergence (fun η => V * |D x η|) (fun n => hAm n x)
      ((hG.integrable.2 x).abs.const_mul V) (fun n => .of_forall (hAb n x)) ?_
    filter_upwards [hthin] with η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hη] with n hn
    rw [(hn x).1, one_mul]
  have hBlim (x) (hx : x ∈ S) : Tendsto (fun n => B n x) atTop (𝓝 (∫ η, v x η * (K x η * G η) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => hBm n x)
      (h2 x hx).abs (fun n => hBb n x hx) ?_
    filter_upwards [hthin] with η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hη] with n hn
    rw [(hn x).1, one_mul]
  have hClim (x) (hx : x ∈ S) : Tendsto (fun n => C n x) atTop (𝓝 0) := by
    have h3 := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) _ (fun n => hCm n x)
      ((h1 x hx).abs.const_mul M) (fun n => hCb n x hx) (by
        filter_upwards [hthin] with η hη
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hη] with n hn
        rw [(hn x).2, zero_mul, zero_mul, mul_zero])
    rwa [integral_zero] at h3
  -- the identity with the cutoff
  let Δ (σ : SpinConfiguration N) : ℝ := ∑ y ∈ Q, d y * ⟪E.q - E.p, (σ y).val⟫_ℝ
  have hid (n) : ∑' x, A n x + (∑ x ∈ S, B n x + ∑ x ∈ S, C n x) =
      ∫ σ, fence E S (δ n) (cover E σ) * κ (cover E σ) * G (cover E σ) * Δ σ ∂ν.toMeasure := by
    have h3 := HasGradient.smooth_mul (h.smooth (hδ n)) hG
    have h4 := (ht Q d _ _ h3).2
    rw [← h4]
    have hB0 (x) (hx : x ∉ S) : B n x + C n x = 0 := by
      simp only [B, C, h.outside x hx, fenceSlope, ite_eq_right hx, mul_zero, zero_mul,
        integral_zero, add_zero]
    have hAs : Summable (A n) := hAsum.of_norm_bounded (hAle n)
    have h5 : ∑' x, (B n x + C n x) = ∑ x ∈ S, (B n x + C n x) := tsum_eq_sum hB0
    rw [← Finset.sum_add_distrib, ← h5,
      ← hAs.tsum_add (summable_of_ne_finset_zero hB0 : Summable fun x => B n x + C n x)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S
    · have hs : Integrable (fun η => v x η * (fence E S (δ n) η * K x η * G η) +
          v x η * (fenceSlope E S (δ n) x η * κ η * G η)) μ := (hBi n x hx).add (hCi n x hx)
      have e1 : B n x + C n x = ∫ η, (v x η * (fence E S (δ n) η * K x η * G η) +
          v x η * (fenceSlope E S (δ n) x η * κ η * G η)) ∂μ :=
        (integral_add (hBi n x hx) (hCi n x hx)).symm
      rw [e1]
      refine (integral_add (hAi n x) hs).symm.trans (integral_congr_ae (.of_forall fun η => ?_))
      change v x η * _ + (v x η * _ + v x η * _) = v x η * _
      ring
    · rw [hB0 x hx, add_zero]
      refine integral_congr_ae (.of_forall fun η => ?_)
      simp only [h.outside x hx, fenceSlope, ite_eq_right hx, mul_zero, zero_mul, add_zero]
      rfl
  have hR : Tendsto (fun n => ∫ σ, fence E S (δ n) (cover E σ) * κ (cover E σ) * G (cover E σ) * Δ σ
      ∂ν.toMeasure) atTop (𝓝 (∫ σ, κ (cover E σ) * (G (cover E σ) * Δ σ) ∂ν.toMeasure)) := by
    have hΔ : Continuous Δ := continuous_difference E Q d
    have hcm := (continuous_cover (N := N) E).measurable
    have hGc : Integrable (fun σ => G (cover E σ)) ν.toMeasure :=
      (integrable_map_measure hG.integrable.1.aestronglyMeasurable hcm.aemeasurable).mp hG.integrable.1
    have hb := abs_difference_le (N := N) E Q d
    refine tendsto_integral_of_dominated_convergence (fun σ => |G (cover E σ)| * (2 * V)) (fun n => ?_)
      (hGc.abs.mul_const _) (fun n => .of_forall fun σ => ?_) ?_
    · exact ((((hfm n).comp hcm).mul (h.measurable.comp hcm)).aestronglyMeasurable.mul
        hGc.aestronglyMeasurable).mul hΔ.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      refine mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) ?_) (hb σ) (abs_nonneg _) (abs_nonneg _)
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 n _)).trans (h.bound _)
    · filter_upwards [Span.ae_cover hthin] with σ hσ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hσ] with n hn
      rw [(hn 0).1, one_mul, mul_assoc]
  refine ⟨hAsum.of_norm_bounded fun x => ?_, ?_⟩
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hG.integrable.2 x).abs.const_mul V) (.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hv x η) (mul_le_of_le_one_left (abs_nonneg _) (h.bound η)) (by positivity) hV
  · have h3 := hAlim.add ((tendsto_finsetSum S hBlim).add (tendsto_finsetSum S hClim))
    simp only [Finset.sum_const_zero, add_zero, hid] at h3
    exact tendsto_nhds_unique h3 hR

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
