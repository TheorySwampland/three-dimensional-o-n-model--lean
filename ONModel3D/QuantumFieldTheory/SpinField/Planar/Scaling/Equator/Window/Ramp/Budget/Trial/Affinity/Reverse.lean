module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Association
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integral comparison for changes with ratios of opposite monotonicity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory Critical.AxialComparison Stress.Fixed.Gap.Arm.Uncolored
open Critical
open scoped unitInterval

variable {V : Type} [Fintype V] {P G H F : (V → I) → ℝ}

theorem opposite_integrals (μ : Measure I) [IsProbabilityMeasure μ]
    (hp : BlockPartition P) (hg : Continuous G) (hh : Continuous H) (hf : Continuous F)
    (hgp : Monotone (fun u => G u / P u)) (hhp : Relative H P)
    (hm : ∀ u, F u * P u ≤ G u * H u) :
    (∫ u, P u ∂Measure.pi fun _ => μ) * (∫ u, F u ∂Measure.pi fun _ => μ) ≤
      (∫ u, G u ∂Measure.pi fun _ => μ) * ∫ u, H u ∂Measure.pi fun _ => μ := by
  have hc : Continuous (fun u => G u / P u) := hg.div hp.continuous fun u => (hp.pos u).ne'
  have hd : Continuous (fun u => H u / P u) := hh.div hp.continuous fun u => (hp.pos u).ne'
  have hi := AmplitudeGrid.opposite μ hp.continuous hc hd
    (fun u => (hp.pos u).le) hp.lattice hgp (hhp.ratio hp.pos)
  simp only [div_mul_cancel₀ _ (hp.pos _).ne'] at hi
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun u => (hp.pos u).le)) hi
  refine integral_mono (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hc.mul hd).mul hp.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro u
  change F u ≤ G u / P u * (H u / P u) * P u
  rw [mul_assoc,div_mul_cancel₀ _ (hp.pos _).ne',div_mul_eq_mul_div,le_div_iff₀ (hp.pos _)]
  exact hm u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
