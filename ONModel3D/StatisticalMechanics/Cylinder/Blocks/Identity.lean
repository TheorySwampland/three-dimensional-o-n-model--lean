module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Parts
import Mathlib.Tactic

/-! Summing the conditional integration identity over the whole block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open FixedCenter.Large.Sign (Blind)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {β h : ℝ} {p : Site →+ X} {c : Fin N}

variable {K : ℝ} {f C : (X → Spin N) → X → ℝ} {D : (X → Spin N) → X → X → ℝ}

def boundary (β : ℝ) (p : Site →+ X) (h : ℝ) (c : Fin N) (B : Finset X) (σ : X → Spin N) :=
  ∑ i ∈ B, flux β p (cov β p h) c i σ

def correction (β : ℝ) (p : Site →+ X) (h : ℝ) (D : (X → Spin N) → X → X → ℝ)
    (B : Finset X) (σ : X → Spin N) :=
  ∑ i ∈ B, diagonal β p h D B i σ

theorem continuous_boundary (c : Fin N) (B : Finset X) :
    Continuous (boundary β p h c B) :=
  continuous_finsetSum _ fun i _ => continuous_flux continuous_cov c i

theorem sum_integrals {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {I : Type} {A : Finset I} {F : I → Ω → ℝ} {V : Ω → ℝ}
    (hF : ∀ i, Continuous (F i)) (hv : Continuous V) :
    (∑ i ∈ A, ∫ σ, F i σ * V σ ∂μ) = ∫ σ, (∑ i ∈ A, F i σ) * V σ ∂μ := by
  simp only [sum_mul]
  exact (integral_finsetSum A fun i _ => integrable_on μ ((hF i).mul hv)).symm

namespace Input

variable (H : Input β p h c f C D K)

include H

theorem continuous_correction (B : Finset X) : Continuous (correction β p h D B) :=
  continuous_finsetSum _ fun i _ => H.continuous_diagonal B i

theorem identity (hc : c ≠ 0) (B : Finset X) :
    (∫ σ, block β p h f B σ ^ 4 ∂Ghost.law N β p h) =
      ∫ σ, block β p h f B σ ^ 3 * (torque c B σ + boundary β p h c B σ) +
        3 * block β p h f B σ ^ 2 * correction β p h D B σ ∂Ghost.law N β p h := by
  let μ := Ghost.law N β p h
  let b := block β p h f B
  have hb : Continuous b := H.continuous_block B
  have hv : Continuous (fun σ => b σ ^ 3) := hb.pow 3
  have hw : Continuous (fun σ => 3 * b σ ^ 2) := (hb.pow 2).const_mul 3
  have he := sum_congr (s₁ := B) rfl fun i _ => H.single hc B i
  rw [sum_add_distrib, sum_add_distrib,
    sum_integrals μ (F := fun i σ => load β p h f σ i) H.continuous_load hv,
    sum_integrals μ (continuous_mark c) hv,
    sum_integrals μ (continuous_flux continuous_cov c) hv,
    sum_integrals μ (H.continuous_diagonal B) hw] at he
  change (∫ σ, b σ * b σ ^ 3 ∂μ) =
    (∫ σ, torque c B σ * b σ ^ 3 ∂μ) +
    (∫ σ, boundary β p h c B σ * b σ ^ 3 ∂μ) +
    (∫ σ, correction β p h D B σ * (3 * b σ ^ 2) ∂μ) at he
  have hg := continuous_torque c B
  have hy := continuous_boundary (β := β) (p := p) (h := h) c B
  have hj := H.continuous_correction B
  rw [← integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop)),
    ← integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop))] at he
  refine Eq.trans ?_ (he.trans ?_) <;> refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  · exact pow_succ' (b σ) 3
  · change torque c B σ * b σ ^ 3 + boundary β p h c B σ * b σ ^ 3 +
      correction β p h D B σ * (3 * b σ ^ 2) =
        b σ ^ 3 * (torque c B σ + boundary β p h c B σ) + 3 * b σ ^ 2 * correction β p h D B σ
    ring

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
