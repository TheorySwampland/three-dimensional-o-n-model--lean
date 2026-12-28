module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall

/-!
# Prediction by the exterior in the full lattice state

A single wall comparison moves the estimate from the free cube to
the original state. The wall is the complete outer layer of the cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open MeasureTheory ProbabilityTheory Filter
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ} {X : Observable} {M : ℝ}

theorem compare (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 2 ≤ s →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box s : Set Site) →
        wallReading ν X s ≤ C * prediction X s := by
  obtain ⟨C,hC,hc⟩ := WallGate.cost_inner ht
  refine ⟨C,hC,?_⟩
  intro s hs X hX hx
  have h₀ : 0 < s := by omega
  have ha : Apart (fun _ : Fin 1 => 0) s := fun i j h => (h (Subsingleton.elim i j)).elim
  have hh := WallGate.wall_bound hν hC h₀ (hc s hs) ha
    (fun _ => gibbsAverage (box (s-1)) X) (fun _ => hX.gibbsAverage _)
    (fun _ => wall_dependsOn h₀ hX.1 hx)
  have hz (σ : SpinConfiguration 2) : moveSpin 0 σ = σ := by
    funext x
    simp [moveSpin]
  rw [wallReading,prediction_wall hX.1]
  simpa only [boxWord,Fin.prod_univ_one,hz,pow_one] using hh

theorem centered (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 2*r ≤ s →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
      (∫ σ, X σ ∂ν.toMeasure) = 0 → ∀ M : ℝ, (∀ σ, |X σ| ≤ M) →
        wallReading ν X s ≤ C * Real.sqrt ((r:ℝ) / s) * M := by
  obtain ⟨C,hC,hc⟩ := compare hν ht
  obtain ⟨D,hD,hd⟩ := bounded_power hν ht
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hd, eventually_ge_atTop 1] with r hr hr' s hs X hX hx h₀ M hM
  exact (hc s (by omega) _ hX (dependsOn_box_mono (by omega) hx)).trans
    ((mul_le_mul_of_nonneg_left (hr s hs X hX hx h₀ M hM) hC.le).trans_eq (by ring))

theorem update_bound (s : ℕ) (hM : ∀ σ, |X σ| ≤ M) (σ : SpinConfiguration 2) :
    |gibbsAverage (box (s-1)) X σ| ≤ M := by
  simpa only [gibbsAverage,probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := X)
      (μ := (StatisticalMechanics.updateLaw betaChi (box (s-1)) σ).toMeasure)
      (C := M) (.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (hM τ))

theorem square_integrable (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) : Integrable (fun σ => X σ ^ 2) ν.toMeasure := by
  simp only [sq]
  exact (hX.mul hX).integrable ν

theorem square (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (hX : IsBoundedObservable X) (hM : ∀ σ, |X σ| ≤ M) :
    (∫ σ, gibbsAverage (box (s-1)) X σ ^ 2 ∂ν.toMeasure) ≤ M * wallReading ν X s := by
  rw [wallReading,← integral_const_mul]
  have hb := hX.gibbsAverage (box (s-1))
  refine integral_mono (square_integrable ν hb) ((hb.integrable ν).abs.const_mul _) ?_
  intro σ
  dsimp only
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (update_bound s hM σ) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
