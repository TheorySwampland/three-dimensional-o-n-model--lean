module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio

/-! Removing the constant part of a centered word. First bound its
critical mean by a single-wall prediction. This leaves only terms with
a nonempty residual group in the finite-order induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Finset MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}
  {C b : ℝ} {X Y : Observable}

theorem mean_bound (hν : IsFreeBoundaryState betaChi ν)
    (hm : 0 < m) (hC : 0 < C) (hc : Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) C)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box m : Set Site)) :
    |∫ σ, X σ ∂ν.toMeasure| ≤ C * prediction X m := by
  let z : Fin 1 → Site := fun _ => 0
  let r : Fin 1 → ℕ := fun _ => m
  have hz : Prediction.Clear z r univ :=
    fun _ _ => ⟨hm,fun i h => (h (Subsingleton.elim _ _)).elim⟩
  have h := Prediction.product (F := fun _ => X) (Y := fun _ => C * prediction X m)
    hν hC (fun _ _ => hc) hz (fun _ => hX)
    (fun _ => by simpa [r,max_eq_right (show 1 ≤ m from hm)] using hs)
    (fun _ => mul_nonneg hC.le (prediction_nonneg _ _)) (fun _ _ => le_rfl)
    (fun _ hi => (hi (mem_univ _)).elim)
  have he (σ : SpinConfiguration 2) : translate 0 σ = σ := by funext i; simp [translate]
  simpa only [Fintype.prod_unique,z,he] using h

theorem constant (m : ℕ) (b : ℝ) : prediction (fun _ => b) m = |b| := by
  rw [prediction_wall measurable_const]
  simp [gibbsAverage]

theorem drop_constant (hν : IsFreeBoundaryState betaChi ν)
    (hm : 0 < m) (hC : 0 < C) (hc : Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) C)
    (hY : IsBoundedObservable Y) (hs : DependsOn Y (box m : Set Site))
    (he : ∀ σ, X σ = Y σ + b) (h : b = 0 ∨ (∫ σ, X σ ∂ν.toMeasure) = 0) :
    prediction X m ≤ (1+C) * prediction Y m := by
  have hb : |b| ≤ C * prediction Y m := by
    rcases h with rfl | h
    · rw [abs_zero]
      exact mul_nonneg hC.le (prediction_nonneg _ _)
    · simp_rw [he] at h
      rw [integral_add (hY.integrable _) (integrable_const _),integral_const,
        probReal_univ,one_smul] at h
      rw [show b = -(∫ σ, Y σ ∂ν.toMeasure) by linarith only [h],abs_neg]
      exact mean_bound hν hm hC hc hY hs
  rw [show X = Y + (fun _ => b) from funext he,add_mul,one_mul]
  exact (prediction_add_le hY (.of_continuous continuous_const) m).trans
    (add_le_add le_rfl ((constant m b).le.trans hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
