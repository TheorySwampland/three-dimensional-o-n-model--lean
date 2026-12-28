module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Step

/-! Recover each fixed radius ratio from tests allowed to concentrate
near that ratio. No uniform mesh threshold across the test measures
is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep


/-- For each neighborhood it suffices to use a single supported
ratio distribution, and an unbounded set of angular resolutions. -/
def Averaged (I : Set ℝ) (F : ℕ → ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ κ ∈ I, ∀ V ∈ 𝓝[I] κ, ∃ ρ : ProbabilityMeasure ℝ, (∀ᵐ v ∂ρ.toMeasure, v ∈ I ∩ V) ∧
    ∀ ε > (0:ℝ), ∃ᶠ n in atTop, Integrable (F n) ρ.toMeasure ∧
      |(∫ v, F n v ∂ρ.toMeasure) - 2*q| < ε

variable {I : Set ℝ} {F : ℕ → ℝ → ℝ} {q κ A M : ℝ} {n : ℕ}

theorem Averaged.point (h : Averaged I F q) (hκ : κ ∈ I) (hc : ContinuousOn (F n) I)
    (hu : ∀ l ≥ n, ∀ v ∈ I, F n v - F l v ∈ Icc 0 A) :
    F n κ - 2*q ∈ Icc 0 A := by
  have hv (ε : ℝ) (hε : 0 < ε) : -2*ε ≤ F n κ - 2*q ∧ F n κ - 2*q ≤ A + 2*ε := by
    have ho : {v | dist (F n v) (F n κ) < ε} ∈ 𝓝[I] κ :=
      Metric.tendsto_nhds.mp (hc κ hκ) ε hε
    obtain ⟨ρ,hρ,ht⟩ := h κ hκ _ ho
    obtain ⟨l,⟨hl,he⟩,hn⟩ := ((ht ε hε).and_eventually (eventually_ge_atTop n)).exists
    have hh : ∀ᵐ v ∂ρ.toMeasure, F n κ - ε - A ≤ F l v ∧ F l v ≤ F n κ + ε := by
      filter_upwards [hρ] with v hmem
      have hv : dist (F n v) (F n κ) < ε := hmem.2
      rw [Real.dist_eq] at hv
      obtain ⟨hl',hu'⟩ := hu l hn v hmem.1
      constructor <;> linarith only [hl',hu',(abs_lt.mp hv).1,(abs_lt.mp hv).2]
    have h₁ : F n κ - ε - A ≤ ∫ v, F l v ∂ρ.toMeasure := by
      simpa using integral_mono_ae (integrable_const _) hl (hh.mono fun _ h => h.1)
    have h₂ : (∫ v, F l v ∂ρ.toMeasure) ≤ F n κ + ε := by
      simpa using integral_mono_ae hl (integrable_const _) (hh.mono fun _ h => h.2)
    constructor <;> linarith only [h₁,h₂,(abs_lt.mp he).1,(abs_lt.mp he).2]
  constructor
  · by_contra! hlt
    have hpos : 0 < (2*q - F n κ)/4 := by linarith
    linarith only [hlt,(hv _ hpos).1]
  by_contra! hlt
  have hpos : 0 < (F n κ - 2*q - A)/4 := by linarith
  linarith only [hlt,(hv _ hpos).2]

namespace Measurement

variable {S : Finset Sweep.Site → ℝ} {r : ℕ → ℝ} (a : Measurement S r I)

theorem estimate (hs : StripEntropy S M) (ha : a.Budget A) (hq : Averaged I a.reading q) :
    ∀ᶠ n in atTop, ∀ κ ∈ I, a.reading n κ - 2*q ∈ Icc 0 (remainder A n) := by
  filter_upwards [a.uniform hs ha,eventually_gt_atTop 0] with n hn hn' κ hκ
  exact hq.point hκ (a.continuous hs.site hn') hn

theorem converge (hs : StripEntropy S M) (ha : a.Budget A) (hq : Averaged I a.reading q) :
    TendstoUniformlyOn a.reading (fun _ => 2*q) atTop I := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [a.estimate hs ha hq,(vanish A).eventually_lt_const hε] with n hn he κ hκ
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (hn κ hκ).1]
  exact (hn κ hκ).2.trans_lt he

end Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio
end
