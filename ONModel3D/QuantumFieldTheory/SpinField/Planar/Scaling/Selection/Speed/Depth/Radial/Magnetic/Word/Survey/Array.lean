module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Injection

/-! Group the injective private array into complete, disjoint
histories and calculate their product average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open MeasureTheory Finset Reference
open UniqueCFT.Report (Law)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open Meet.Mixing.Private (observe array)
open scoped Classical

variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {Ω : Type} [MeasurableSpace Ω]
    (U : Sensor Ω A) (x : Ω)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem array_average (p : I → J → Law A) (g : I → (J → A) → ℝ) :
    (Law.array (fun t : I × J => p t.1 t.2)).mean (fun y => ∏ i, g i (fun j => y (i,j))) =
      ∏ i, (Law.array (p i)).mean (g i) := by
  rw [← Law.array_factor (fun i => Law.array (p i)) g]
  refine Fintype.sum_equiv (Equiv.curry I J A) _ _ fun y => ?_
  exact congrArg (· * ∏ i, g i (fun j => y (i,j)))
    (Fintype.prod_prod_type (fun t : I × J => (p t.1 t.2).mass (y t)))

theorem injective_average (e : I × J → Site) (he : Function.Injective e)
    (g : I → (J → A) → ℝ) :
    (∫ y, ∏ i, g i (fun j => y (e (i,j))) ∂U.given x) =
      ∏ i, (Law.array (fun j => U.read x (e (i,j)))).mean (g i) :=
  (restricted U x e he (fun y => ∏ i, g i (fun j => y (i,j)))).trans
    (array_average (fun i j => U.read x (e (i,j))) g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
