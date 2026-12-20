module

public import ONModel3D.Definition
public import Mathlib.Probability.Moments.Covariance

/-! Positive association after finitely many positive one-site tilts,
embedding/association/rank.md, lines 3–5. Indices in a window may repeat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Radial

open ProbabilityTheory

def Positive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w F G : Ω → ℝ) : Prop :=
  (∫ σ, w σ * F σ ∂μ) * (∫ σ, w σ * G σ ∂μ) ≤
    (∫ σ, w σ ∂μ) * (∫ σ, w σ * (F σ * G σ) ∂μ)

theorem Positive.cov_nonneg {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} (h : Positive μ 1 F G) (hF : Continuous F) (hG : Continuous G) :
    0 ≤ covariance F G μ := by
  rw [covariance_eq_sub (hF.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hG.memLp_of_hasCompactSupport (.of_compactSpace _)), sub_nonneg]
  simpa only [Positive, Pi.mul_apply, Pi.one_apply, one_mul, integral_const, probReal_univ, one_smul] using h

variable {N : ℕ+} {V T : Type}

def values (r : Spin N → ℝ) (i : T → V) (σ : V → Spin N) (t : T) : ℝ := r (σ (i t))

theorem continuous_values {r : Spin N → ℝ} (hr : Continuous r) (i : T → V) :
    Continuous (values r i) :=
  continuous_pi fun t => hr.comp (continuous_apply (i t))

def Associated (μ : Measure (V → Spin N)) (r : Spin N → ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (i : J → V) (w : J → ℝ → ℝ),
    (∀ j, Continuous (w j)) → (∀ j u, u ∈ Set.Icc (0:ℝ) 1 → 0 < w j u) →
    ∀ A B : (J → ℝ) → ℝ, Continuous A → Continuous B →
    MonotoneOn A (Set.Icc 0 1) → MonotoneOn B (Set.Icc 0 1) →
    Positive μ (fun σ => ∏ j, w j (values r i σ j)) (A ∘ values r i) (B ∘ values r i)

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
