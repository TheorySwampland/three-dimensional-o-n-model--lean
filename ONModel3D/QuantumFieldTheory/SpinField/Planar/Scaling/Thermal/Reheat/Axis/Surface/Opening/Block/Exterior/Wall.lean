module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Pinning the inner cube compares the full wall mean to the
free prediction, uniformly throughout the thermal band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior

open Critical Stress.Fixed Stress.Fixed.Construction
open MeasureTheory ProbabilityTheory Filter
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Smooth.Exterior (square_integrable)

variable {β : ℝ} {X : Observable} {M : ℝ}

def wallMean (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (s : ℕ) :=
  ∫ σ, |Detect.gibbsAverage β (box (s-1)) X σ| ∂ν.toMeasure

theorem compare :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Detect.Row β ν →
      ∀ s : ℕ, 2 ≤ s →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box s : Set Site) →
        wallMean β ν X s ≤ C * Detect.prediction β X s := by
  obtain ⟨C,hC,hc⟩ := WallGate.heatedPinning Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro β ν hν s hs X hX hx
  have h₀ : 0 < s := by omega
  have ha : Apart (fun _ : Fin 1 => 0) s := fun i j h => (h (Subsingleton.elim i j)).elim
  have hh := Detect.wall_bound hν hC h₀ (hc β hν.pos.le hν.le s h₀).1 ha
    (fun _ => Detect.gibbsAverage β (box (s-1)) X) (fun _ => Detect.bounded_update hX _)
    (fun _ => Detect.wall_dependsOn h₀ hX.1 hx)
  have hz (σ : SpinConfiguration 2) : moveSpin 0 σ = σ := by
    funext x
    simp [moveSpin]
  rw [wallMean,Detect.prediction_wall hX.1]
  simpa only [boxWord,Fin.prod_univ_one,hz,pow_one] using hh

theorem centered :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Detect.Row β ν →
      ∀ r s : ℕ, 1 ≤ r → 2*r ≤ s →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
      (∫ σ, X σ ∂ν.toMeasure) = 0 → ∀ M : ℝ, (∀ σ, |X σ| ≤ M) →
        wallMean β ν X s ≤ C * Real.sqrt ((r:ℝ) / s) * M := by
  obtain ⟨C,hC,hc⟩ := compare
  obtain ⟨D,hD,hd⟩ := power
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro β ν hν r s hr hs X hX hx h₀ M hM
  exact (hc β ν hν s (by omega) _ hX (dependsOn_box_mono (by omega) hx)).trans
    ((mul_le_mul_of_nonneg_left (hd β ν hν r s hr hs X hX hx h₀ M hM) hC.le).trans_eq (by ring))

theorem square (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (hX : IsBoundedObservable X) (hM : ∀ σ, |X σ| ≤ M) :
    (∫ σ, Detect.gibbsAverage β (box (s-1)) X σ ^ 2 ∂ν.toMeasure) ≤ M * wallMean β ν X s := by
  rw [wallMean,← integral_const_mul]
  have hb := Detect.bounded_update (β := β) hX (box (s-1))
  refine integral_mono (square_integrable ν hb) ((hb.integrable ν).abs.const_mul _) ?_
  intro σ
  dsimp only
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (Detect.Displacement.Report.estimate (β := β) s hM σ) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior
end
