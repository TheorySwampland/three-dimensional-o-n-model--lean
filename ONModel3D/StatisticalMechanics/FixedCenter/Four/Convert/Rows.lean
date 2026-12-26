module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Mesh
import Mathlib.Probability.ProductMeasure

/-! Group the two real coordinate increments of each branch over the entire
time mesh. The resulting branch paths are independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert

open Finset MeasureTheory
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ : ℝ}

variable (I J : Type) [Fintype I] [Fintype J]
  {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem curry_preserving :
    MeasurePreserving (MeasurableEquiv.curry I J X) (Measure.pi fun _ : I × J => μ)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ) := by
  refine ⟨(MeasurableEquiv.curry I J X).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (fun (_ : I) (_ : J) => μ)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

theorem transpose_preserving :
    MeasurePreserving (fun W : I → J → X => fun j i => W i j)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : J => Measure.pi fun _ : I => μ) := by
  have hp := measurePreserving_arrowCongr' (fun _ : I × J => μ) (fun _ : J × I => μ)
    (Equiv.prodComm I J) (MeasurableEquiv.refl X) (fun _ => MeasurePreserving.id μ)
  exact (curry_preserving J I μ).comp (hp.comp ((curry_preserving I J μ).symm _))

def rows (W : Mesh.Sample m (I × J)) (i : I) : Mesh.Sample m J := fun l k => W l (i,k)

theorem rows_preserving (m : ℕ) (Δ : ℝ) :
    MeasurePreserving (rows I J) (Mesh.law m (I × J) Δ)
      (Measure.pi fun _ : I => Mesh.law m J Δ) := by
  have h : MeasurePreserving (fun W : Mesh.Sample m (I × J) => fun l i k => W l (i,k))
      (Mesh.law m (I × J) Δ)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : I => Mesh.step J Δ) :=
    measurePreserving_pi _ _ (fun _ => curry_preserving I J (ProbabilityTheory.gaussianReal 0 Δ.toNNReal))
  exact (transpose_preserving (Fin m) I (Mesh.step J Δ)).comp h

omit [Fintype I] [Fintype J] in
theorem X_rows (W : Mesh.Sample m (I × J)) (i : I) (l : ℕ) (k : J) :
    Mesh.X (rows I J W i) l k = Mesh.X W l (i,k) := by
  rw [Mesh.X_apply, Mesh.X_apply]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert
end
