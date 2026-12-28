module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Information
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Relative density of the added angle pattern

The reference measure on a new angle record is the independent
sphere law, taken only over its previously hidden coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable (ν : Channel.State) (X : ℝ) {U J P : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

theorem reading_eq (hP : P ⊆ U \ J) :
    reading ν X U J D A p P =
      (reference 2 P).withDensity fun e => ENNReal.ofReal (nextDensity ν X U J D A p P e) := by
  have hc := nextDensity_continuous ν X U J D A p P
  have hi : Integrable (nextDensity ν X U J D A p P) (reference 2 P) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_reading ν X D A p hP F.continuous,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun e => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (nextDensity_pos ..).le])

theorem integral_reading_density (hP : P ⊆ U \ J) (f : Pattern 2 P → ℝ) :
    (∫ e, f e ∂reading ν X U J D A p P) =
      ∫ e, nextDensity ν X U J D A p P e * f e ∂reference 2 P := by
  rw [reading_eq ν X D A p hP,integral_withDensity_eq_integral_toReal_smul
    (nextDensity_continuous ..).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun e => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (nextDensity_pos ..).le])

theorem fill_read (P : Finset Site) (p : Sample) :
    fill P (p,read P p.1.1) = p := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
  by_cases hi : i ∈ P <;> simp [fill,White.fill,fillRegion,LayerBridge.Exterior.read,hi]

theorem conditional_truth (U J P : Finset Site) :
    conditional ν X U (labels (White.labels J D) A) (old (truth P)) p =
      nextDensity ν X U J D A p P (read P p.1.1) := by
  have hu : labels (White.labels J D) A ∪ old (truth P) = labels (White.labels (J ∪ P) D) A := by
    simp only [labels,White.labels,truth_union,old_union]
    ac_rfl
  have h₁ (S : Finset Site) : (White.labels S D).toLeft = S := by
    ext i
    simp [White.labels]
  have h₂ (S : Finset Site) : (White.labels S D).toRight = D := by
    ext ⟨i,v⟩
    simp [White.labels,truth]
  simp only [conditional,nextDensity,fill_read,hu,likelihood,labels_left,labels_right,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
