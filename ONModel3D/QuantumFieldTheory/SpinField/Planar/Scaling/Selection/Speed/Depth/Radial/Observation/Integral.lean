module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Source
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Derivative convergence at fixed offsets controls jumps at bounded moving offsets. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory Set
open scoped Topology

private theorem derivative_window {G b : ℝ → ℝ} {s : ℕ → ℝ} {t₀ η B γ R : ℝ}
    (hη : 0 < η) (hb : ∀ t ≥ t₀, 0 ≤ b t) (hB : ∀ t ≥ t₀, b t ≤ B)
    (hγ : 0 < γ) (hγ' : γ < 1) (hs : Tendsto s atTop atTop) (hR : 0 < R)
    (hG : Bound (exponential b t₀ η) γ G)
    (hpeak : ∀ n, exponential b t₀ η (s n) ≤ 2 * b (s n))
    (herr : ∀ n, error γ (s n) ≤ b (s n)) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ R →
      DifferentiableAt ℝ G (s n + u) ∧ ‖deriv G (s n + u) / b (s n)‖ ≤ M := by
  obtain ⟨A, hA, hA'⟩ := hG
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hA'.and (Source.error_window hγ hγ' R hR))
  let M := A * (2 * Real.exp (η * R) + 2)
  have hM : 0 ≤ M := mul_nonneg hA (add_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) two_pos.le)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hs.eventually_ge_atTop (L + R)] with n hn u hu
  have ht : L ≤ s n + u := by linarith only [hn, (abs_le.mp hu).1]
  have hp : 0 < b (s n) := (error_pos _ _).trans_le (herr n)
  have hdist : |s n + u - s n| ≤ R := by rwa [add_sub_cancel_left]
  have hdist' : |s n - (s n + u)| ≤ R := (abs_sub_comm _ _).trans_le hdist
  have h₁ : exponential b t₀ η (s n + u) ≤ (2 * Real.exp (η * R)) * b (s n) := by
    calc
      _ ≤ Real.exp (η * |s n + u - s n|) * exponential b t₀ η (s n) :=
        exponential_le_mul hη.le hb hB _ _
      _ ≤ Real.exp (η * R) * (2 * b (s n)) :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hη.le)) (hpeak n)
          (exponential_nonneg hη.le hb hB _) (Real.exp_pos _).le
      _ = _ := by ring
  have h₂ : error γ (s n + u) ≤ 2 * b (s n) :=
    ((hL _ ht).2 (s n) hdist').trans (mul_le_mul_of_nonneg_left (herr n) two_pos.le)
  refine ⟨(hL _ ht).1.1, ?_⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine ((hL _ ht).1.2.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA)).trans_eq ?_
  unfold M
  ring

private theorem moving_jump {G : ℝ → ℝ} {s a : ℕ → ℝ} {v ℓ C M : ℝ}
    (hℓ : 0 < ℓ)
    (hwin : ∀ᶠ n in atTop, ∀ t ∈ Icc (-C) (C + ℓ),
      DifferentiableAt ℝ G (s n + t) ∧ ‖deriv G (s n + t) / a n‖ ≤ M)
    (hlim : ∀ t : ℝ, Tendsto (fun n => deriv G (s n + t) / a n) atTop (𝓝 v))
    (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ C) :
    Tendsto (fun n => (a n)⁻¹ * (G (s n + u n + ℓ) - G (s n + u n))) atTop (𝓝 (ℓ * v)) := by
  let J := Ioc (-C) (C + ℓ)
  let d (n : ℕ) (t : ℝ) := deriv G (s n + t) / a n
  let e (n : ℕ) (t : ℝ) := ‖d n t - v‖
  have hmeas (n : ℕ) : Measurable (d n) :=
    ((measurable_deriv G).comp (measurable_const.add measurable_id)).div_const _
  have hJ : ∀ᵐ t ∂volume.restrict J, t ∈ J := ae_restrict_mem measurableSet_Ioc
  have hint (c : ℝ) : IntegrableOn (fun _ : ℝ => c) J := integrableOn_const measure_Ioc_lt_top.ne
  have hnorm : Tendsto (fun n => ∫ t in J, e n t) atTop (𝓝 0) := by
    have hdom : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict J, ‖e n t‖ ≤ M + ‖v‖ := by
      filter_upwards [hwin] with n hn
      filter_upwards [hJ] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg (d n t - v))]
      exact (norm_sub_le _ _).trans (add_le_add_left (hn t (Ioc_subset_Icc_self ht)).2 _)
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict J) (F := e) (f := fun _ : ℝ => (0 : ℝ)) (fun _ => M + ‖v‖)
      (.of_forall fun n => ((hmeas n).sub measurable_const).norm.aestronglyMeasurable)
      hdom (hint _) (.of_forall fun t => by
        simpa only [sub_self, norm_zero] using ((hlim t).sub_const v).norm)
    simpa only [integral_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hnorm
  filter_upwards [hwin] with n hn
  have hle : u n ≤ u n + ℓ := le_add_of_nonneg_right hℓ.le
  have hleft : -C ≤ u n := (abs_le.mp (hu n)).1
  have hright : u n + ℓ ≤ C + ℓ := add_le_add_left (abs_le.mp (hu n)).2 _
  have hsub : Ioc (u n) (u n + ℓ) ⊆ J := Ioc_subset_Ioc hleft hright
  have hdInt : IntegrableOn (d n) J := by
    refine Integrable.mono' (hint M) (hmeas n).aestronglyMeasurable ?_
    exact hJ.mono fun t ht => (hn t (Ioc_subset_Icc_self ht)).2
  have heInt : IntegrableOn (fun t => d n t - v) J := hdInt.sub (hint v)
  let F (t : ℝ) := G (s n + t) / a n - t * v
  have hF (t : ℝ) (ht : t ∈ Icc (u n) (u n + ℓ)) : HasDerivAt F (d n t - v) t := by
    have hd := (hn t (Icc_subset_Icc hleft hright ht)).1.hasDerivAt
    simpa only [F, d, Pi.sub_def, one_mul] using
      ((hd.comp_const_add (s n) t).div_const (a n)).sub ((hasDerivAt_id' t).mul_const v)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt) (fun t ht => hF t (Ioo_subset_Icc_self ht))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (heInt.mono_set hsub))
  have heq : (a n)⁻¹ * (G (s n + u n + ℓ) - G (s n + u n)) - ℓ * v =
      ∫ t in u n..u n+ℓ, d n t - v := by
    rw [hFTC]
    simp only [F, ← add_assoc, div_eq_mul_inv]
    ring
  rw [heq, intervalIntegral.integral_of_le hle]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set (Integrable.norm heInt) (.of_forall fun _ => norm_nonneg _) hsub.eventuallySubset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ι : Type} [Fintype ι] {b : ℝ → ℝ} {t₀ η B γ ℓ : ℝ}

/-- Pointwise convergence of rescaled derivatives at each fixed offset
gives convergence of the rescaled jump at every bounded moving offset. -/
theorem jump_limit_fixed (hℓ : 0 < ℓ) (hη : 0 < η)
    (hb : ∀ t ≥ t₀, 0 ≤ b t) (hB : ∀ t ≥ t₀, b t ≤ B) (hγ : 0 < γ) (hγ' : γ < 1)
    (hv : ∀ i, Bound (exponential b t₀ η) γ (measurement ν S p i ∘ spacing))
    (D : ι → Separate.Test) {s : ℕ → ℝ} {v : ι → ℝ} (hs : Tendsto s atTop atTop)
    (hpeak : ∀ n, exponential b t₀ η (s n) ≤ 2 * b (s n))
    (herr : ∀ n, error γ (s n) ≤ b (s n))
    (hderiv : ∀ u : ℝ, ∀ i,
      Tendsto (fun n => deriv (measurement ν S p (D i) ∘ spacing) (s n + u) / b (s n))
        atTop (𝓝 (v i)))
    (u : ℕ → ℝ) (hu : ∃ C : ℝ, ∀ n, |u n| ≤ C) :
    Tendsto (fun n => (b (s n))⁻¹ • jump ν S p D ℓ (s n + u n)) atTop (𝓝 (ℓ • v)) := by
  obtain ⟨C, hC⟩ := hu
  have hC₀ := (abs_nonneg _).trans (hC 0)
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨M, _, hM⟩ := derivative_window hη hb hB hγ hγ' hs
    (add_pos_of_nonneg_of_pos hC₀ hℓ) (hv (D i)) hpeak herr
  refine moving_jump (G := measurement ν S p (D i) ∘ spacing) (M := M) hℓ ?_
    (fun t => hderiv t i) u hC
  filter_upwards [hM] with n hn t ht
  exact hn t (abs_le.mpr ⟨(neg_le_neg (le_add_of_nonneg_right hℓ.le)).trans ht.1, ht.2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
