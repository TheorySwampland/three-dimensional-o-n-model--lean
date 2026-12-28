module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Score

/-! An exact four-entropy expression for the finite magnetic
redraw cost. -/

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

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open scoped ENNReal

variable {n : ℕ} (hn : h ≤ n)

def entropy (n : ℕ) := -(∫ σ, Real.log (marginal n (coord n σ)) ∂vacuum)

def exteriorEntropy := -(∫ σ, Real.log (erased S hn (coord n σ)) ∂vacuum)

/-- Conditional mutual information of the core and the finite far
window given the rim. The Haar terms cancel. -/
def conditionalCost :=
  exteriorEntropy S hn + entropy h - entropy n - exteriorEntropy S (le_refl h)

theorem log_integrable {f : Test (Patch n)} (hp : ∀ x, 0 < f x) :
    Integrable (fun σ => Real.log (f (coord n σ))) vacuum :=
  ((f.continuous.log (fun x => (hp x).ne')).comp (coord n).continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem score_integrable : Integrable (score S hn) vacuum :=
  (log_integrable (marginal_pos n)).sub (log_integrable (erased_pos S hn))

theorem score_mean :
    (∫ σ, score S hn σ ∂vacuum) = exteriorEntropy S hn - entropy n := by
  unfold score entropy exteriorEntropy
  rw [integral_sub (log_integrable (marginal_pos n)) (log_integrable (erased_pos S hn))]
  ring

theorem ratio_mean :
    (∫ σ, Real.log (ratio S hn (coord n σ)) ∂vacuum) = conditionalCost S hn := by
  simp only [log_ratio]
  rw [integral_sub (score_integrable ..) (score_integrable ..),score_mean,score_mean,conditionalCost]
  ring

theorem cost_eq : cost S n = ENNReal.ofReal (conditionalCost S hn) := by
  rw [cost_ratio S hn,ratio_mean]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
