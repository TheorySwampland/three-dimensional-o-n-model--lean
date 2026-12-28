module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Excess
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Clipping the cube projection retains locality even if the witness
for the approximation on the inner sphere reads the entire field.
The error is measured in the full state before mirror transfer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Filter MeasureTheory Critical
open NonGaussian (betaChi)
open Prediction (Probe Approx normalized normalized_bounded normalized_local)
open Stress.Fixed (prediction IsBoundedObservable gibbsAverage)
open Stress.Fixed.Construction
open Stress.Fixed.Shell (mirror Transfers)
open Stress.Fixed.Construction.Trim (clip bounded_clip clip_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t r n : ℕ}
  {X Y Z : Probe} {C D ε η : ℝ}

open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Stress.Fixed.Shell (integral_flip flip_bounded)

private theorem square (hX : IsBoundedObservable X) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    Integrable (fun σ => X σ ^ 2) μ.toMeasure := by
  simpa only [sq] using (hX.mul hX).integrable μ

theorem mirror_le (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (he : 0 ≤ ε) (hs : (∫ σ, X σ ^ 2 ∂ν.toMeasure) ≤ ε ^ 2) (k : ℕ) :
    mirror ν X k ≤ ε := by
  have h := OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (square hX ν) (square (flip_bounded hX 2 (2 * k)) ν)
  have hi := integral_flip hν 2 (2*k) (X := fun σ => X σ ^ 2) (hX.1.pow_const 2)
  rw [hi, Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
  exact Real.sqrt_le_iff.mpr ⟨he, (le_abs_self _).trans (h.trans hs)⟩

theorem clipped_square (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (hD : 0 ≤ D) (hb : ∀ σ, |Z σ| ≤ D)
    (he : gibbsAverage (box (t-1)) Y = X) :
    (∫ σ, (X σ - clip D (X σ)) ^ 2 ∂ν.toMeasure) ≤
      ∫ σ, (Y σ - Z σ) ^ 2 ∂ν.toMeasure := by
  let B := box (t-1)
  have h₂ := hY.sub hZ
  have hm : MemLp (Y-Z) 2 ν.toMeasure :=
    (memLp_two_iff_integrable_sq h₂.1.aestronglyMeasurable).mpr (square h₂ ν)
  refine le_trans ?_ ((preservesWall_state hν t).memLp hm).2
  refine integral_mono (square (hX.sub (bounded_clip hD hX.1)) ν)
    (square (h₂.gibbsAverage B) ν) ?_
  intro σ
  let μ := (StatisticalMechanics.updateLaw betaChi B σ).toMeasure
  have hs : |∫ τ, Z τ ∂μ| ≤ D := by
    rw [← Real.norm_eq_abs]
    simpa [μ] using norm_integral_le_of_norm_le_const (μ := μ) (f := Z)
      (Eventually.of_forall fun τ => by simpa using hb τ)
  change (X σ - clip D (X σ)) ^ 2 ≤ (∫ τ, (Y-Z) τ ∂μ)^2
  have hu : (∫ τ, Y τ ∂μ) = X σ := congrFun he σ
  rw [integral_sub' (hY.integrable _) (hZ.integrable _), hu, sq_le_sq, Prediction.clip_gap hD]
  exact max_le (abs_nonneg _) ((sub_le_sub_left hs _).trans (abs_sub_abs_le_abs_sub _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
