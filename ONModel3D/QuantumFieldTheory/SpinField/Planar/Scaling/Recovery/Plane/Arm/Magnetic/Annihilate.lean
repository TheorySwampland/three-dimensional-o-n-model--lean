module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! An integrable function on a compact space that integrates to zero
against every continuous function vanishes almost everywhere. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem clip_dist {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |max 0 (min 1 y) - x| ≤ |y - x| := by
  have h := abs_max_sub_max_le_max (0:ℝ) (min 1 y) 0 (min 1 x)
  have h' := abs_min_sub_min_le_max (1:ℝ) y 1 x
  rw [min_eq_right hx.2, max_eq_right hx.1] at h
  rw [min_eq_right hx.2] at h'
  simp only [sub_self, abs_zero] at h h'
  exact h.trans (max_le (abs_nonneg _) (h'.trans (max_le (abs_nonneg _) le_rfl)))

theorem zero_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [IsFiniteMeasure m] [m.Regular]
    {F : X → ℂ} (hF : Integrable F m)
    (h : ∀ φ : C(X,ℝ), ∫ x, (φ x : ℂ) * F x ∂m = 0) : F =ᵐ[m] 0 := by
  classical
  refine hF.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  let f : X → ℝ := s.indicator (fun _ => 1)
  have hf : Integrable f m := (integrable_const (1:ℝ)).indicator hs
  have hf₀ (x : X) : f x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ s <;> simp [f, hx]
  have he (n : ℕ) : ENNReal.ofReal (1/((n:ℝ)+1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat).ne'
  choose g hg _ using fun n : ℕ => hf.exists_boundedContinuous_lintegral_sub_le (he n)
  let c (n : ℕ) : C(X,ℝ) :=
    ⟨fun x => max 0 (min 1 (g n x)), continuous_const.max (continuous_const.min (g n).continuous)⟩
  have hc (n : ℕ) (x : X) : |c n x| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (le_max_left _ _), max_le zero_le_one (min_le_left _ _)⟩
  have hlim : Tendsto (fun n => eLpNorm (⇑(c n) - f) 1 m) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((c n).continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable)]
    refine (lintegral_mono fun x => ?_).trans (hg n)
    rw [eNorm_le_iff_norm_le, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (f x)]
    exact clip_dist (hf₀ x)
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ := m) (p := 1) one_ne_zero hlim).exists_seq_tendsto_ae
  have hint := tendsto_integral_of_dominated_convergence (μ := m)
    (F := fun i x => (c (k i) x : ℂ) * F x) (f := fun x => (f x : ℂ) * F x) (fun x => ‖F x‖)
    (fun i => ((Complex.continuous_ofReal.comp (c (k i)).continuous).aestronglyMeasurable).mul
      hF.aestronglyMeasurable) hF.norm
    (fun i => .of_forall fun x => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc _ x))
    (hk.mono fun x hx => ((Complex.continuous_ofReal.tendsto _).comp hx).mul_const _)
  have hz : ∫ x, (f x : ℂ) * F x ∂m = 0 := by
    refine tendsto_nhds_unique hint ?_
    simp only [h]
    exact tendsto_const_nhds
  rw [← integral_indicator hs, ← hz]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [f, hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic
