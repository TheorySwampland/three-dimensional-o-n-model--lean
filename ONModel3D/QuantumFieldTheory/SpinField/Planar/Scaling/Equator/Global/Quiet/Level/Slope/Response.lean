module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Variation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Tactic.Linarith

/-! The averaged variation of a layer is a first order response as soon as
it is supermodular for two changes separated by two gaps. The limit is
then the mean of the profile times the averaged radial derivative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Layer

open Filter MeasureTheory Set
open scoped Topology

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {α β δ : ℝ} {η : ℝ → ℝ}
    (L : Layer ρ α β δ)

include L

private theorem variation_mono (hη : Continuous η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioo α β) (hn : 0 ≤ η) {h : ℝ} (hh : 0 < h) {f g : C(Circle, ℝ)}
    (hf : ‖h • f‖ < δ) (hg : ‖h • g‖ < δ)
    (hfg : ∀ r ∈ Ioo α β, ρ r (h • f) ≤ ρ r (h • g)) :
    variation ρ η h f ≤ variation ρ η h g := by
  rw [← sub_nonneg, L.variation_sub hη hc hs hg hf]
  refine mul_nonneg (inv_nonneg.mpr hh.le) (integral_nonneg fun r => ?_)
  by_cases hr : r ∈ Ioo α β
  · exact mul_nonneg (hn r) (sub_nonneg.mpr (hfg r hr))
  · change 0 ≤ η r * _
    rw [image_eq_zero_of_notMem_tsupport fun h => hr (hs h), zero_mul]

/-- The averaged variation is asymptotically a first order response. -/
theorem quotient (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioo α β) (hn : 0 ≤ η)
    (hsup : ∀ (u f g : C(Circle, ℝ)) (z : Circle) (r s : ℝ), r < s → 0 ≤ f → 0 ≤ g →
      (∀ w, r < dist w z → f w = 0) → (∀ w, dist w z < s → g w = 0) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ h in 𝓝[>] (0:ℝ), variation ρ η h (u+f) + variation ρ η h (u+g) ≤
          variation ρ η h (u+f+g) + variation ρ η h u + ε) :
    Quotient (variation ρ η) (𝓝[>] 0) (-∫ r, deriv η r * ρ r 0) := by
  have hz : ∀ h, variation ρ η h 0 = 0 := fun h => by simp [variation]
  refine ⟨tendsto_const_nhds.congr fun h => (hz h).symm,fun f g hfg => ?_,fun c f => ?_,
    fun f c => L.variation_shift hη hc hs f c,fun f v => ?_,hsup⟩
  · filter_upwards [self_mem_nhdsWithin,small L.pos f,small L.pos g] with h hh hf hg
    refine L.variation_mono hη.continuous hc hs hn hh hf hg fun r hr => L.mono r hr _ _ hf hg ?_
    intro z
    exact mul_le_mul_of_nonneg_left (hfg z) (le_of_lt hh)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [small L.pos f] with h hf
    symm
    rw [sub_eq_zero, variation, variation]
    congr 1
    refine integral_congr_ae (.of_forall fun r => ?_)
    by_cases hr : r ∈ Ioo α β
    · dsimp only
      rw [show h • turned c f = turned c (h • f) from rfl, L.turn r hr c _ hf]
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport fun h => hr (hs h), zero_mul, zero_mul]
  · let a := -∫ r, deriv η r * ρ r 0
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let e := ε/(2*(|a|+1))
    have he : 0 < e := by positivity
    have hea : e * |a| < ε/2 := by
      have h₁ : e * (|a|+1) = ε/2 := by
        dsimp only [e]
        field_simp
      linarith only [h₁,he]
    let p := f + tilt v
    have hu := (L.variation_shift hη hc hs p e)
    have hl := (L.variation_shift hη hc hs p (-e))
    have hsm (c h : ℝ) : h • (p + ContinuousMap.const Circle c) =
        h • p + ContinuousMap.const Circle (c*h) := by
      ext z
      change h * (p z + c) = h * p z + c * h
      ring
    have hle := le_abs_self (e*a)
    have hle' := neg_abs_le (e*a)
    rw [abs_mul, abs_of_pos he] at hle hle'
    filter_upwards [self_mem_nhdsWithin,L.move f v e he,small L.pos f,small L.pos p,
      small L.pos (p + ContinuousMap.const _ e),small L.pos (p + ContinuousMap.const _ (-e)),
      hu.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε)),
      hl.eventually_const_lt (sub_lt_self _ (half_pos hε))] with h hh hm hf hp hpu hpl h₁ h₂
    have h₃ := L.variation_mono hη.continuous hc hs hn hh hf hpu fun r hr => by
      rw [hsm]
      exact (hm r hr).2
    have h₄ := L.variation_mono hη.continuous hc hs hn hh hpl hf fun r hr => by
      rw [hsm, neg_mul]
      have he' : h • p + ContinuousMap.const Circle (-(e*h)) =
          h • p - ContinuousMap.const Circle (e*h) := by
        ext z
        change h * p z + -(e*h) = h * p z - e*h
        ring
      rw [he']
      exact (hm r hr).1
    change variation ρ η h (p + ContinuousMap.const _ e) - variation ρ η h p < e*a + ε/2 at h₁
    change -e*a - ε/2 < variation ρ η h (p + ContinuousMap.const _ (-e)) - variation ρ η h p at h₂
    rw [Real.dist_eq, sub_zero, abs_lt]
    change -ε < variation ρ η h p - variation ρ η h f ∧ variation ρ η h p - variation ρ η h f < ε
    constructor
    · linarith only [h₁,h₃,hea,hle]
    · linarith only [h₂,h₄,hea,hle]

/-- First variation of the averaged set function. -/
theorem variation_tendsto (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioo α β) (hn : 0 ≤ η)
    (hsup : ∀ (u f g : C(Circle, ℝ)) (z : Circle) (r s : ℝ), r < s → 0 ≤ f → 0 ≤ g →
      (∀ w, r < dist w z → f w = 0) → (∀ w, dist w z < s → g w = 0) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ h in 𝓝[>] (0:ℝ), variation ρ η h (u+f) + variation ρ η h (u+g) ≤
          variation ρ η h (u+f+g) + variation ρ η h u + ε)
    (μ : Measure Circle) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : C(Circle, ℝ)) :
    Tendsto (fun h => variation ρ η h f) (𝓝[>] 0)
      (𝓝 ((-∫ r, deriv η r * ρ r 0) * ∫ z, f z ∂μ)) :=
  (L.quotient hη hc hs hn hsup).tendsto μ f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Layer
