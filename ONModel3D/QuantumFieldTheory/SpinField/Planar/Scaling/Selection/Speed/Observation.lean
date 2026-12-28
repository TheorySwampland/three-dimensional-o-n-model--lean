module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A derivative bound controls both complete steps and partial steps
on the log scale, with a separate constant for each real observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Filter Set
open scoped Topology

/-- The real observation may incur a smoothing error in its derivative. -/
def Bound (H : ℝ → ℝ) (β : ℝ) (G : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, DifferentiableAt ℝ G t ∧
    |deriv G t| ≤ C * (H t + error β t)

variable {s₀ ℓ β ξ r C : ℝ} {H G : ℝ → ℝ}

/-- A pure derivative bound suffices. -/
theorem Bound.of_deriv (hC : 0 ≤ C)
    (hG : ∀ᶠ t in atTop, DifferentiableAt ℝ G t ∧ |deriv G t| ≤ C * H t) :
    Bound H β G :=
  ⟨C, hC, hG.mono fun _ ht => ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (error_pos _ _).le) hC)⟩⟩

/-- A fixed smaller exponent absorbs every positive power of the
smoothing radius. The power may depend on the observation. -/
theorem error_rpow_le (hβξ : β < ξ) (hr : 0 < r) :
    ∀ᶠ t in atTop, error ξ t ^ r ≤ error β t := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hβξ)).eventually_ge_atTop (1 / r)] with t ht h
  rw [Real.rpow_sub ht, le_div_iff₀ (Real.rpow_pos_of_pos ht _), div_mul_eq_mul_div,
    one_mul, div_le_iff₀ hr] at h
  rw [error, error, ← Real.exp_mul, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  exact h

theorem Bound.of_smoothing (hC : 0 ≤ C) (hβξ : β < ξ) (hr : 0 < r)
    (hG : ∀ᶠ t in atTop, DifferentiableAt ℝ G t ∧
      |deriv G t| ≤ C * (H t + error ξ t ^ r)) : Bound H β G := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [hG, error_rpow_le hβξ hr] with t ht he
  exact ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hC)⟩

/-- A single starting cost controls all displacements up to the next
mesh point, including that endpoint. -/
theorem Bound.window (hG : Bound H β G) (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (h : Envelope H ℓ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc (time s₀ ℓ n) (time s₀ ℓ n + ℓ),
      |G t - G (time s₀ ℓ n)| ≤ K * cost H β s₀ ℓ n := by
  obtain ⟨C, hC, hG⟩ := hG
  obtain ⟨u, hu⟩ := eventually_atTop.mp hG
  obtain ⟨D, hD, hcomp⟩ := h.compare
  have ht := tendsto_time s₀ hℓ
  refine ⟨C * D * ℓ, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 0, ht.eventually_ge_atTop u,
    ht.eventually hcomp] with n hn hnu hcmp t ht'
  have hd (x : ℝ) (hx : x ∈ Icc (time s₀ ℓ n) (time s₀ ℓ n + ℓ)) :=
    (hu x (hnu.trans hx.1)).1.hasDerivAt.hasDerivWithinAt
      (s := Icc (time s₀ ℓ n) (time s₀ ℓ n + ℓ))
  have hbound (x : ℝ) (hx : x ∈ Ico (time s₀ ℓ n) (time s₀ ℓ n + ℓ)) :
      ‖deriv G x‖ ≤ C * D * cost H β s₀ ℓ n := by
    have herr := error_antitone hβ hn (hn.trans hx.1) hx.1
    rw [Real.norm_eq_abs, mul_assoc]
    refine (hu x (hnu.trans hx.1)).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [cost, mul_add]
    exact add_le_add (hcmp x (Ico_subset_Icc_self hx)).2
      (herr.trans (le_mul_of_one_le_left (error_pos _ _).le hD))
  rw [← Real.norm_eq_abs, mul_right_comm (C * D) ℓ]
  refine (norm_image_sub_le_of_norm_deriv_le_segment' hd hbound t ht').trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ht'.2)
    (mul_nonneg (mul_nonneg hC (zero_le_one.trans hD)) (h.cost_nonneg _ _ _))

theorem Bound.step (hG : Bound H β G) (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (h : Envelope H ℓ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, |G (time s₀ ℓ (n + 1)) - G (time s₀ ℓ n)| ≤
      K * cost H β s₀ ℓ n := by
  obtain ⟨K, hK⟩ := hG.window s₀ hℓ hβ h
  refine ⟨K, ?_⟩
  filter_upwards [hK] with n hn
  rw [time_succ]
  exact hn _ ⟨le_add_of_nonneg_right hℓ.le, le_rfl⟩

/-- The index sequence and the offset inside the step may both vary. -/
theorem Bound.tendsto_sub (hG : Bound H β G) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (h : Envelope H ℓ) {b : ℕ → ℕ} {t : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (ht : ∀ᶠ j in atTop, t j ∈ Icc (time s₀ ℓ (b j)) (time s₀ ℓ (b j) + ℓ)) :
    Tendsto (fun j => G (t j) - G (time s₀ ℓ (b j))) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hG.window s₀ hℓ hβ h
  have hlim := ((h.tendsto_cost s₀ hℓ hβ).comp hb).const_mul K
  rw [mul_zero] at hlim
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [ht, hb.eventually hK] with j hj hkj using hkj _ hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
