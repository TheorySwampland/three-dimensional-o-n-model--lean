module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Rate

/-! Apply the bound for an arbitrary list of separated connections
to the actual two-color event in the observed annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open StatisticalMechanics MeasureTheory
open Scaling.Thermal.Exclusion.Detection (BadSix)
open scoped Classical

variable {A : Finset Site} {s L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {C δ : ℝ}

theorem Many.of_tail (h : Many μ A s L δ) (ht : Tail μ A s L C)
    (hC : 0 ≤ C) (hs : 1 ≤ s) (hL : 64 * s ≤ L) :
    (∑ ω : BondState A with BadSix s L ω, weight μ ω) ≤ 2 * C * δ ^ 6 :=
  (Scaling.Thermal.Exclusion.Detection.Six.pairEstimate h).of_tail ht hC hs hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open StatisticalMechanics Filter MeasureTheory Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Arm (BondState window)
open Arm.Band (firstAt last Many Tail)
open scoped Classical

variable {σ C K P : ℝ} {t u L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem many_rate (hp : Thin.PowerOne σ C K) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L)
    (hj : ∀ δ : ℝ, 0 ≤ δ →
      Angle.UniformCross (window u L) (firstAt u (64*t) L) (last u L) δ →
      Many μ (window u L) (64*t) L (2*δ))
    (htail : Tail μ (window u L) (64*t) L P) (hP : 0 ≤ P) :
    (∑ ω : BondState (window u L) with BadSix (64*t) L ω, Arm.Band.weight μ ω) ≤
      price σ C K P * ((t:ℝ)/L) ^ (σ * 6) :=
  rate hp hσ hC ht hL (fun δ hδ he => pairEstimate (hj δ hδ he)) htail hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
