module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Charge.Flow
import Mathlib.Tactic.Ring

/-! Sum the actual scalar coordinates over both white tables.
Each pair of sites contributes four pairs of real coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset Filter UniqueCFT.Entropy
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos boxSum_pos axial boxDensity)
open Equator.Window Equator.Window.Ramp
open Equator.Window.Bridge (Layout panel panel_price panel_sq panel_nonneg miss)
open Equator.Window.Prediction (magnetic magnetic_pos magnetic_sq)
open Thermal.Infrared.Panel.White.Bridge.Limit (empty)

variable {Λ J P Q U : Finset Site} {L R : Panel} {M d β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {f g : Ramp.Channel.Field → ℝ}

def missed (ν : ProbabilityMeasure (SpinConfiguration 2)) (J Λ : Finset Site)
    (β : ℝ) (x y : Site) :=
  (twoPoint ν (y-x) * miss ν J x y Λ)^β

def missedTotal (ν : ProbabilityMeasure (SpinConfiguration 2)) (J Λ : Finset Site)
    (β : ℝ) (L R : Panel) :=
  ∑ x ∈ L.support, ∑ y ∈ R.support, missed ν J Λ β x y

theorem missed_nonneg (hν : IsFreeBoundaryState betaChi ν) (J Λ : Finset Site)
    (β : ℝ) (x y : Site) : 0 ≤ missed ν J Λ β x y :=
  Real.rpow_nonneg (mul_nonneg (NonGaussian.Threshold.twoPoint_nonneg hν _)
    (Bridge.miss_bounds hν J x y Λ).1) _

theorem site_cost (hν : IsFreeBoundaryState betaChi ν) (hL : L.support ⊆ Λ)
    (hR : R.support ⊆ Λ) (hM : 0 ≤ M) (hl : L.Fits L.support M) (hr : R.Fits R.support M)
    {Z : ℝ} (hZ : 0 ≤ Z) (β : ℝ) (J : Finset Site) (s : ℕ) :
    let A := panel L (boxSum ν s) hL
    let B := panel R (boxSum ν s) hR
    Flow.sumCost A B (fun i j => Z * missed ν J Λ β i.1.val j.1.val) ≤
      4 * (M / boxSum ν s)^2 * Z * missedTotal ν J Λ β L R := by
  intro A B
  let X := boxSum ν s
  let W := missed ν J Λ β
  have hX : 0 < X := boxSum_pos hν s
  unfold Flow.sumCost
  calc
    _ ≤ ∑ i : ↥L.support × Fin 2, ∑ j : ↥R.support × Fin 2,
        ((M/X)^2*Z)*W i.1.val j.1.val := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc,← mul_assoc]
      have he := mul_le_mul (panel_sq L X hL hX hl i) (panel_sq R X hR hX hr j)
        (sq_nonneg _) (div_nonneg hM hX.le)
      rw [sq (M/X)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hZ)
        (missed_nonneg hν J Λ β _ _)
    _ = _ := by
      simp_rw [← mul_sum]
      rw [Bridge.site_pair_sum]
      unfold missedTotal X W
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
