module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Reflection squares written as mixed products in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {β : ℝ}

variable {K L : Type} {i : Fin 3} {h : ℤ}

theorem prediction_marks (s : ℕ) {Z : Observable} (hZ : Measurable Z) (l : L ⊕ L) :
    prediction β (marks L i Z l) s = prediction β Z s := by
  cases l
  · rfl
  · change prediction β (fun σ => Z (σ ∘ (Normal.axis i).mirror (2*0))) s = _
    rw [mul_zero,prediction_mirror hZ]

variable [Fintype K] [Fintype L] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem pair_mixed (hν : Row β ν) (B : K → Block)
    (L : Type) [Fintype L] (i : Fin 3) (h : ℤ) (Z : Observable) :
    pair ν i h (marked L Z (word β ν B)) (marked L Z (word β ν B)) =
      ∫ σ, (∏ l, marks L i Z l (moveSpin (poles L i h l) σ)) *
        (∏ k, Door.factor β ν (copies B i h k).bonds σ * (copies B i h k).test σ)
        ∂ν.toMeasure := by
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change marked L Z (word β ν B) σ * marked L Z (word β ν B) (σ ∘ (Normal.axis i).mirror (2*h)) =
    _ * (∏ k, value β ν (copies B i h k) σ)
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  have hz : moveSpin 0 σ = σ := by funext x; simp [moveSpin]
  simp only [marks,poles,copies,Sum.elim_inl,Sum.elim_inr,hz,pole_evaluation,marked,
    word,value_reflect hν]
  exact mul_mul_mul_comm _ _ _ _

theorem marks_bound {Z : Observable} (hz : Measurable Z) {s : ℕ} {R : ℝ}
    (hZ : prediction β Z s ≤ R) :
    (∏ l, prediction β (marks L i Z l) s) ≤ R ^ Fintype.card (L ⊕ L) := by
  simp only [prediction_marks _ hz, Finset.prod_const,Finset.card_univ]
  exact pow_le_pow_left₀ (prediction_nonneg _ _) hZ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
