module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pressure with its two growing powers removed has a finite limit.
The same tail estimate applies at every cap strength above the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source

open Filter Real Set
open scoped Topology

variable {R D : ℝ → ℝ} {s t ν A : ℝ}

private theorem tail_lower (hs : 0 < s) (hst : s ≤ t)
    (hd : ∀ r ∈ Icc s t, HasDerivAt R (D r) r)
    (hb : ∀ r ∈ Icc s t, -(ν * A * r ^ (-ν - 1)) ≤ D r) :
    R s - A * s ^ (-ν) ≤ R t - A * t ^ (-ν) := by
  let u := fun r : ℝ => R r - A * r ^ (-ν)
  have hu (r) (hr : r ∈ Icc s t) :
      HasDerivAt u (D r - A * (-ν * r ^ (-ν - 1))) r :=
    (hd r hr).sub ((hasDerivAt_rpow_const (p := -ν)
      (Or.inl (hs.trans_le hr.1).ne')).const_mul A)
  have hm : MonotoneOn u (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hu r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hu r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(hu r (interior_subset hr)).deriv]
    linarith only [hb r (interior_subset hr)]
  exact hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

private theorem tail_distance (hs : 0 < s) (hst : s ≤ t) (hA : 0 ≤ A)
    (hd : ∀ r ∈ Icc s t, HasDerivAt R (D r) r)
    (hb : ∀ r ∈ Icc s t, |D r| ≤ ν * A * r ^ (-ν - 1)) :
    |R s - R t| ≤ A * s ^ (-ν) := by
  have hl := tail_lower hs hst hd fun r hr => (abs_le.mp (hb r hr)).1
  have hu := tail_lower (R := fun x => -R x) (D := fun x => -D x)
    (ν := ν) (A := A) hs hst (fun r hr => (hd r hr).neg)
    fun r hr => neg_le_neg (abs_le.mp (hb r hr)).2
  have h₀ := mul_nonneg hA (rpow_nonneg (hs.le.trans hst) (-ν))
  exact abs_le.mpr ⟨by linarith only [hu, h₀], by linarith only [hl, h₀]⟩

/-- Integrating the spherical pressure remainder loses exactly one
power of the source. The threshold is unchanged. -/
theorem finite_part (hs : 0 < s) (hν : 0 < ν) (hA : 0 ≤ A)
    (hd : ∀ r ≥ s, HasDerivAt R (D r) r)
    (hb : ∀ r ≥ s, |D r| ≤ ν * A * r ^ (-ν - 1)) :
    ∃ f, Tendsto R atTop (𝓝 f) ∧ ∀ r ≥ s, |R r - f| ≤ A * r ^ (-ν) := by
  have he (r t : ℝ) (hr : s ≤ r) (hrt : r ≤ t) : |R r - R t| ≤ A * r ^ (-ν) :=
    tail_distance (hs.trans_le hr) hrt hA (fun x hx => hd x (hr.trans hx.1))
      fun x hx => hb x (hr.trans hx.1)
  have hh := (tendsto_rpow_neg_atTop hν).const_mul A
  rw [mul_zero] at hh
  have hc : Cauchy (map R atTop) := by
    refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 ((eventually_ge_atTop s).and (hh.eventually
      (gt_mem_nhds hε)))
    refine ⟨R '' Ici b, image_mem_map (Ici_mem_atTop b), ?_⟩
    rintro _ ⟨r, hr, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Real.dist_eq]
    rcases le_total r t with h | h
    · exact (he r t (hb r hr).1 h).trans_lt (hb r hr).2
    · rw [abs_sub_comm]
      exact (he t r (hb t ht).1 h).trans_lt (hb t ht).2
  obtain ⟨f, hf⟩ := CompleteSpace.complete hc
  refine ⟨f, hf, fun r hr => ?_⟩
  exact le_of_tendsto ((show Tendsto R atTop (𝓝 f) from hf).const_sub (R r)).abs
    ((eventually_ge_atTop r).mono (he r · hr ·))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source
end
