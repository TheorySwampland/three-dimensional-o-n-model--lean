module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The single-radius transport estimate with a threshold for each length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift

open Filter Real Set
open scoped Topology
open MeasureTheory StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q mask cap)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p z α : ℝ}

private theorem cuts {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) (hp : 0 < p)
    (hpc : p ≤ 1/(4*C)) (z : ℝ) :
    ∀ᶠ k in atTop, ∀ x ≤ Window.aperture z k,
      exp x ≤ δ ∧ C * (p + (exp x)^(1/12:ℝ)) ≤ 1/2 := by
  have h := (Potential.opening_valid (le_refl (exp z))).small.mono_right nhdsWithin_le_nhds
  filter_upwards [h.eventually (gt_mem_nhds hd),
    h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < p^12))] with k hk hv x hx
  have ho : exp x ≤ Potential.opening z k := exp_le_exp.mpr hx
  have ht : (exp x)^(1/12:ℝ) ≤ p := by
    have hle := rpow_le_rpow (exp_pos x).le (ho.trans (le_of_lt hv))
      (by norm_num : (0 : ℝ) ≤ 1/12)
    have he := pow_rpow_inv_natCast hp.le (by decide : (12 : ℕ) ≠ 0)
    norm_num at he
    rw [he] at hle
    exact hle
  refine ⟨ho.trans (le_of_lt hk), ?_⟩
  have hb := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hpc
  linarith only [hb, mul_le_mul_of_nonneg_left ht hC.le]

/-- Fix the aperture exponent and the signal threshold independently
of the moving-radius limit. Only its rate and the observation times
may depend on the realization of that estimate. -/
theorem adjust (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 < α) (ha' : α < 1/64) :
    ∃ p₀ M : ℝ, p₀ ∈ Ioc (0:ℝ) (1/384) ∧ 0 ≤ M ∧
      ∀ p ∈ Ioc (0:ℝ) p₀, Lower.Late (entropy ν) α p M →
      ∀ z ≤ (0:ℝ), ∃ (T : ℕ → ℝ) (C ρ : ℝ), Monotone T ∧ 0 ≤ C ∧
        ρ ∈ Ioc (0:ℝ) (7/50) ∧ Adjusted (entropy ν) α p z T (Window.lossRate C ρ) := by
  obtain ⟨δ,C,A,hδ,hδ',hC,hA,hflow⟩ := Solo.bound hν ha ha'
  obtain ⟨B,hB,hcut⟩ := Retained.bound hν ha ha'
  obtain ⟨K,hK,hx⟩ := Solo.strip_bound hν ha
  refine ⟨min (1/384) (1/(4*C)), 4*(1+K), ⟨by positivity,min_le_left ..⟩,
    by positivity,?_⟩
  rintro p ⟨hp,hp'⟩ ⟨γ,D,v,hγ,hD,hv,hl⟩ z hz
  have hcuts := cuts hC hδ hp (hp'.trans (min_le_right ..)) z
  have hp₁ := hp'.trans (min_le_left ..)
  have hp₂ : p ≤ 1/12 := hp₁.trans (by norm_num)
  have hl' : ∀ᶠ k in atTop, ∀ᶠ t in atTop,
      smooth α (signal (entropy ν) (q p 1)) t ≤ 4*(1+K) →
      smooth α (pairLog (entropy ν)) t -
        smooth α (Probe.Straight.arm (entropy ν) (span k)) t ≤ D * span k ^ γ := by
    filter_upwards [(span_tendsto.mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hv)] with k hk
    exact hl _ ⟨(span_mem k).1,le_of_lt hk⟩
  obtain ⟨T,hT,ht⟩ := thresholds hl'
  refine ⟨T,cost A B K D,exponent γ,hT,cost_nonneg hA.le hB hK hD,
    ⟨exponent_pos hγ,min_le_left ..⟩,?_⟩
  filter_upwards [hcuts,cut_small hz B hB hγ,ht] with k hk hu ht' t hlate x hx'
  obtain ⟨he,hsmall⟩ := hk x hx'
  have he' : exp x ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,he.trans (hδ'.le.trans (by norm_num))⟩
  have hmask := Solo.mask_lower hν ha hC.le hp he' hsmall t
  have hhalf : smooth α (signal (entropy ν) (q p 1)) t ≤
      2 * smooth α (signal (entropy ν) (mask C p (exp x))) t := by linarith only [hmask]
  exact budget hA.le hB hK hD hz hx' (hu x hx') (hx t) (arm_positive hν ha k t)
    hhalf (hcut p ⟨hp,hp₁⟩ _ he' C hC.le hsmall _ (span_mem k) t)
    (ht' t hlate) (hflow p ⟨hp,hp₂⟩ x t he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift
end
