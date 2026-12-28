module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Exhaust
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Uniform continuity of readings under strongly continuous
rotations. The estimate at positive resolvent parameter uses a bound
only for graph trials with nonnegative score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open ClosedSubmodule Projection.Axis Filter MeasureTheory Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K L : ClosedSubmodule ℝ E} {x y : E} {t : ℝ}

private theorem value_change (K : ClosedSubmodule ℝ E) (x y : E) (ht : 0 < t) :
    value K x t ≤ value K y t + 2 * ‖x - y‖ * (2 * ‖x‖ / t) := by
  have hp : 0 ≤ value K y t := by
    simpa [trial] using trial_le y ht (K := K) (a := 0) (b := 0) (by simp [Relation])
  apply value_le
  intro a b h
  by_cases hn : trial x t a b ≤ 0
  · exact hn.trans (by positivity)
  have ha : ‖a‖ ≤ 2 * ‖x‖ / t := by
    rcases (norm_nonneg a).eq_or_lt with he | he
    · rw [← he]
      positivity
    apply (le_div_iff₀ ht).mpr
    apply le_of_mul_le_mul_left _ he
    rw [trial] at hn
    nlinarith only [hn, real_inner_le_norm x a, sq_nonneg ‖b‖]
  have hd := (real_inner_le_norm (x - y) a).trans
    (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  rw [inner_sub_left] at hd
  have hv := trial_le y ht h
  rw [trial] at hv ⊢
  linarith only [hd, hv]

theorem resolvent_change {U : E ≃ₗᵢ[ℂ] E} (h : ∀ z, z ∈ K ↔ U z ∈ L) (x : E)
    (ht : 0 < t) :
    |resolvent K x t - resolvent L x t| ≤ 2 * ‖U x - x‖ * (2 * ‖x‖ / t) := by
  have he : value K x t = value L (U x) t := by
    apply le_antisymm (value_mono (V := U.toLinearIsometry) (fun z => (h z).mp) x ht)
    have hu (z) (hz : z ∈ L) : U.symm z ∈ K :=
      (h _).mpr (by rwa [U.apply_symm_apply])
    simpa using value_mono (V := U.symm.toLinearIsometry) hu (U x) ht
  rw [resolvent, resolvent, sub_sub_sub_cancel_right, he]
  have hp := value_change L (U x) x ht
  have hm := value_change L x (U x) ht
  rw [U.norm_map] at hp
  rw [norm_sub_rev] at hm
  exact abs_sub_le_iff.mpr ⟨by linarith only [hp], by linarith only [hm]⟩

theorem form_orbit {F G : ℕ → ClosedSubmodule ℝ E} {U : ℕ → E ≃ₗᵢ[ℂ] E}
    (hi : FiniteForm K x) (hj : FiniteForm L x)
    (hf : ∀ n, K ≤ F n ∧ F n ≤ L) (hg : ∀ n, K ≤ G n ∧ G n ≤ L)
    (hr : ∀ n z, z ∈ F n ↔ U n z ∈ G n) (hu : Tendsto (fun n => U n x) atTop (𝓝 x)) :
    Tendsto (fun n => form (F n) x - form (G n) x) atTop (𝓝 0) := by
  have hF (n) : FiniteForm (F n) x := hi.between hj (hf n).1 (hf n).2
  have hG (n) : FiniteForm (G n) x := hi.between hj (hg n).1 (hg n).2
  have hm : Tendsto
      (fun n => ∫ t in Ioi (0 : ℝ), resolvent (F n) x t - resolvent (G n) x t)
      atTop (𝓝 (∫ _t in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => resolvent L x t - resolvent K x t)
      (fun n => (hF n).aestronglyMeasurable.sub (hG n).aestronglyMeasurable)
      (hj.sub hi) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr
        ⟨sub_le_sub (resolvent_le (hf n).2 x ht) (resolvent_le (hg n).1 x ht),
         sub_le_sub (resolvent_le (hg n).2 x ht) (resolvent_le (hf n).1 x ht)⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hh := ((hu.sub_const x).norm.const_mul 2).mul_const (2 * ‖x‖ / t)
      rw [sub_self, norm_zero, mul_zero, zero_mul] at hh
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => resolvent_change (hr n) x ht) hh
  rw [integral_zero] at hm
  have hh := hm.div_const (2 * Real.pi)
  rw [zero_div] at hh
  exact hh.congr fun n => by rw [integral_sub (hF n) (hG n), sub_div]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
