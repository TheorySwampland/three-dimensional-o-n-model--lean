module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Variation
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing trial predictions before and after the old windows

The change in one mean is controlled by its centered numerator and the
change in normalization. The latter is multiplied by the bounded posterior
mean, so no lower bound on the old likelihood is needed for this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2)

def innovation : ℝ :=
  evidence ν X U J D A p * prediction ν X U J D A p j i -
    prediction ν X U J D ∅ p j i

theorem measurable_prediction :
    Measurable fun p => prediction ν X U J D A p j i :=
  ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2)).stronglyMeasurable
    |>.integral_kernel (κ := stateKernel ν X U J D A) |>.measurable

theorem measurable_innovation :
    Measurable fun p => innovation ν X U J D A p j i :=
  ((measurable_evidence ..).mul (measurable_prediction ..)).sub (measurable_prediction ..)

theorem innovation_eq :
    innovation ν X U J D A p j i =
      ∫ σ, (factor A ((σ,p.1.2),p.2) - 1) * Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i
        ∂(state ν X U J D ∅ p).toMeasure := by
  have hc : Continuous (fun σ => Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i) := (Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2)
  simp only [innovation,prediction,sub_mul,one_mul]
  rw [posterior_tilt ν X U J D A p hc.measurable]
  refine (integral_sub ?_ ?_).symm
  · exact ((continuous_factor A p).mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem prediction_sub_le :
    |prediction ν X U J D A p j i - prediction ν X U J D ∅ p j i| ≤
      |innovation ν X U J D A p j i| + |evidence ν X U J D A p - 1| * (1 / 4) := by
  let a := prediction ν X U J D A p j i
  let b := prediction ν X U J D ∅ p j i
  let L := evidence ν X U J D A p
  have h : a - b = (L * a - b) - (L - 1) * a := by ring
  change |a - b| ≤ |L * a - b| + |L - 1| * (1 / 4)
  rw [h]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (prediction_bound ..) (abs_nonneg _)

/-- Sufficient test on a record before drawing a further wall or sign. -/
def Good (Q : Finset Site) (v : ℝ) : Prop :=
  deviation ν X U J D A p Q ≤ v / 4 ∧ ∀ i, |innovation ν X U J D A p j i| ≤ v / 4

variable {U J} {Q : Finset Site} {v : ℝ}

theorem measurableSet_good (hq : Q ⊆ U \ J) :
    MeasurableSet {p | Good ν X U J D A p j Q v} := by
  simp only [Good,Set.ofPred_and,Set.ofPred_forall]
  exact (measurableSet_le (measurable_deviation ν X D A hq) measurable_const).inter
    (MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_innovation ..).abs measurable_const)

theorem perturbation (hq : Q ⊆ U \ J) (hv : v ≤ 1)
    (h : Good ν X U J D A p j Q v) :
    (∫ x, |nextDensity ν X U J D A p Q x - nextDensity ν X U J D ∅ p Q x| ∂reference 2 Q) ≤ v ∧
      ∀ i, (prediction ν X U J D A p j i - prediction ν X U J D ∅ p j i) ^ 2 ≤ v := by
  have hi := h.1
  have hl := (evidence_sub_one_le ν X D A p hq).trans hi
  have hv' : 0 ≤ v := by linarith [abs_nonneg (evidence ν X U J D A p - 1)]
  refine ⟨(variation_le ν X D A p hq (by linarith)).trans (by linarith), fun i => ?_⟩
  have hb := (prediction_sub_le ν X U J D A p j i).trans
    (add_le_add (h.2 i) (mul_le_mul_of_nonneg_right hl (by norm_num)))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (show _ ≤ v by linarith) 2).trans
    (by nlinarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
