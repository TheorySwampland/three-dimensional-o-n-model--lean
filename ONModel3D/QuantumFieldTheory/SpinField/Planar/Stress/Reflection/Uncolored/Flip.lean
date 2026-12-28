module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Angle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Independent reflections of clusters

A table of signs acts by complex conjugation on the selected clusters.
The product circle law is invariant. If the boundary values sharing a
representative agree in sign, reflecting the actual angles gives the
same sum as assigning signs to their absolute imaginary parts.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical.AxialComparison StatisticalMechanics.PhaseDiagram MeasureTheory Filter

variable {V : Type}

def flip (q : V → V) (r : V → Bool) (a : V → Circle) (i : V) : Circle :=
  reflect (r (q i)) (a i)

theorem continuous_flip (q : V → V) (r : V → Bool) : Continuous (flip q r) := by
  refine continuous_pi fun i => ?_
  by_cases he : r (q i) = true
  · simp only [flip, reflect, ite_eq_left he]
    exact continuous_apply i
  · simp only [flip, reflect, ite_eq_right he]
    exact (continuous_apply i).inv

theorem flip_preserving [Fintype V] (q : V → V) (r : V → Bool) :
    MeasurePreserving (flip q r) (XY.product V) (XY.product V) := by
  refine measurePreserving_pi _ _ (f := fun i => reflect (r (q i))) (fun i => ?_)
  cases r (q i)
  · exact Measure.measurePreserving_inv XY.uniform
  · exact MeasurePreserving.id _

theorem integral_sum_flip [Fintype V] [DecidableEq V] (q : V → V)
    {F : (V → Circle) → ℝ} (hF : Continuous F) :
    (∫ a, ∑ r, F (flip q r a) ∂XY.product V) =
      (Fintype.card (V → Bool) : ℝ) * ∫ a, F a ∂XY.product V := by
  have he (r) : (∫ a, F (flip q r a) ∂XY.product V) = ∫ a, F a ∂XY.product V := by
    have hp := flip_preserving q r
    rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq]
  have hi (r) : Integrable (fun a => F (flip q r a)) (XY.product V) :=
    (hF.comp (continuous_flip q r)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun r _ => hi r)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A representative has the sign of every boundary site it represents. -/
def Compatible (B : Finset V) (q : V → V) (a : V → Circle) : Prop :=
  ∀ i ∈ B, adjustSign (XY.im (a i)) = adjustSign (XY.im (a (q i)))

variable {q : V → V} {a : V → Circle} {B : Finset V}

theorem Compatible.reindex [Fintype V] [DecidableEq V] (h : Compatible B q a)
    (F : (V → Circle) → ℝ) (hs : ∀ z w, (∀ i ∈ B, z i = w i) → F z = F w) :
    (∑ r, F (flip q r a)) = ∑ r, F (orient q a r) := by
  let e : Equiv.Perm (V → Bool) := Equiv.piCongrRight fun i => adjustSign (XY.im (a i))
  symm
  refine Fintype.sum_equiv e _ _ fun r => hs _ _ (fun i hi => ?_)
  apply Circle.ext
  apply Complex.ext
  · change XY.re (orient q a r i) = XY.re (flip q (e r) a i)
    simp only [orient, flip, re_reflect, re_positive]
  · change XY.im (orient q a r i) = XY.im (flip q (e r) a i)
    simp only [orient, flip, im_reflect, im_positive]
    rw [adjustSign_apply, h i hi]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
