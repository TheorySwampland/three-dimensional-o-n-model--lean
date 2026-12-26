module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Identity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict.Result

/-! Two arbitrary coarse labels reduce to two copies of a single layer by the elementary covariance inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

variable {a e : Tag f n}

open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

theorem covariance {U V : SpinConfiguration N → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : |∫ σ, U σ * U σ ∂ν.toMeasure| ≤ P) (hv : |∫ σ, V σ * V σ ∂ν.toMeasure| ≤ P) :
    |∫ σ, U σ * V σ ∂ν.toMeasure| ≤ P := by
  have h₁ := (hU.mul hU).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have h₂ := (hV.mul hV).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have h₃ := (hU.mul hV).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have he : ∀ σ, |U σ * V σ| ≤ (U σ * U σ + V σ * V σ)/2 := by
    intro σ
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (U σ + V σ),sq_nonneg (U σ - V σ)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono h₃.abs ((h₁.add h₂).div_const 2) he).trans ?_)
  simp only [Pi.add_apply,integral_div,integral_add h₁ h₂]
  change ((∫ σ, U σ * U σ ∂ν.toMeasure) + (∫ σ, V σ * V σ ∂ν.toMeasure))/2 ≤ P
  linarith [(le_abs_self _).trans hu,(le_abs_self _).trans hv]

theorem diagonal (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hK : 0 < K) (r : Fin n → Fin B)
    {l l' : Fin n} (hne : l ≠ l')
    (hd : ∀ p : Fin B, |A.block i j ν R K (fun _ : Fin n => p) {.inr l,.inr l'}| ≤ P) :
    |A.block i j ν R K r {.inr l,.inr l'}| ≤ P := by
  rw [Small.two_coarse h hr hs hK r hne]
  have hh (p : Fin B) := hd p
  simp only [Small.two_coarse h hr hs hK _ hne] at hh
  exact covariance layer_continuous layer_continuous (hh (r l)) (hh (r l'))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short
end
