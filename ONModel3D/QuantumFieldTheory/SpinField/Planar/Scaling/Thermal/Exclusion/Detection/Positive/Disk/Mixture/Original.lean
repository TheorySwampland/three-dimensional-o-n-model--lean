module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Variables

/-! Resampling the whole square under the Gibbs specification
identifies the original state as a pushforward with positive density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

theorem tilt_test {w : C(Sample S,ℝ)} (hw : ∀ t, 0 < w t) (F : Observable) :
    (∫ σ, F σ ∂(tilted S w).map (paste S)) =
      ∫ p, ∫ x, w (p,x) * F (paste S (p,x)) ∂prior (Core S) ∂Split.law S := by
  rw [integral_map (paste S).continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable,
    tilted,integral_withDensity_eq_integral_toReal_smul
      w.continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw _).le,smul_eq_mul]
  have hi : Integrable (fun t => w t * F (paste S t)) (baseLaw S) :=
    (w.continuous.mul (F.continuous.comp (paste S).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact integral_prod _ hi

theorem true_test (F : Observable) :
    (∫ σ, F σ ∂vacuum) =
      ∫ p, ∫ x, full S (p,x) * F (paste S (p,x)) ∂prior (Core S) ∂Split.law S := by
  have hp : (∫ σ, F σ ∂vacuum) = ∫ σ, Wall.predict (square h) F σ ∂vacuum := by
    simpa only [mul_one] using Wall.pull (A := square h) F (H := fun _ => 1)
      measurable_const (fun _ _ _ => rfl) (integrable_const _)
  have hc : Continuous (fun p : Base S =>
      ∫ x, full S (p,x) * F (paste S (p,x)) ∂prior (Core S)) :=
    continuous_integral (f := fun p x => full S (p,x) * F (paste S (p,x)))
      ((full S).continuous.mul (F.continuous.comp (paste S).continuous))
  rw [hp,Split.law,integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let g : Test (Patch h) := ⟨fun q => normalized h (σ,q) * F (fillRegion (square h) σ q),
    ((normalized h).continuous.comp (continuous_const.prodMk continuous_id)).mul
      (F.continuous.comp (continuous_fill _ _))⟩
  refine Eq.trans ?_ (Split.integral S g).symm
  change ((∫ x, F (fillRegion (square h) σ x) * Square.density h σ x ∂prior (Patch h)) /
    Square.mass h σ) = _
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (mul_div_assoc _ _ _).trans (mul_comm _ _)

theorem actual : vacuum = (tilted S (full S)).map (paste S) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  exact (true_test S F.toContinuousMap).trans (tilt_test S (full_pos S) F.toContinuousMap).symm

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
