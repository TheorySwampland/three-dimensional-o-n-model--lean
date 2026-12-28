module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Pin

/-! Relative angles measured from the second root have product Haar
law. Thus wiring both roots is equivalent to wiring the first one
and pinning the sites of the second endpoint at angle zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian
open LayerBridge.Twist (pinned fixAngles continuous_fixAngles)

variable {V E : Type}

/-- Coordinates relative to the outer root `some none`. -/
private def relative (V : Type) : (Option (Option V) → Circle) →* (Option V → Circle) where
  toFun z y := z (y.map some) / z (some none)
  map_one' := by ext; simp
  map_mul' := by
    intro z w
    funext y
    exact (div_mul_div_comm _ _ _ _).symm

private theorem continuous_relative (V : Type) : Continuous (relative V) :=
  continuous_pi fun y => (continuous_apply (y.map some)).div' (continuous_apply (some none))

private theorem relative_surjective (V : Type) : Function.Surjective (relative V) := by
  intro z
  refine ⟨fun i => i.elim (z none) (fun j => j.elim 1 (fun x => z (some x))), ?_⟩
  funext x
  cases x <;> exact div_one _

private theorem integral_relative [Fintype V] {H : (Option V → Circle) → ℝ}
    (hH : Continuous H) :
    (∫ z, H (relative V z) ∂XY.product (Option (Option V))) =
      ∫ z, H z ∂XY.product (Option V) := by
  have h : MeasurePreserving (relative V) (XY.product (Option (Option V))) (XY.product (Option V)) :=
    MonoidHom.measurePreserving (continuous_relative V) (relative_surjective V) (by simp)
  rw [← integral_map h.aemeasurable hH.aestronglyMeasurable, h.map_eq]

variable [DecidableEq V]

def oneRoot (A : Finset V) (x : V) : Option V :=
  if x ∈ A then none else some x

private theorem at_vertex (A B : Finset V) (z : Option (Option V) → Circle) (x : V) :
    fixAngles (B.image some) 1 (relative V z) (oneRoot A x) =
      z (root A B x) / z (some none) := by
  by_cases ha : x ∈ A
  · simp [fixAngles, oneRoot, root, ha, relative]
  by_cases hb : x ∈ B
  · simp [fixAngles, oneRoot, root, ha, hb]
  simp [fixAngles, oneRoot, root, ha, hb, relative]

variable [Fintype V] [Fintype E] (g : Bridge.Graph V E) (A B : Finset V)

omit [Fintype V] in
private theorem relative_weight (z : Option (Option V) → Circle) :
    XY.angleWeight (identify g (root A B)).charge g.coupling 1 z =
      XY.angleWeight (identify g (oneRoot A)).charge g.coupling 1
        (fixAngles (B.image some) 1 (relative V z)) := by
  have he (e : E) : (identify g (root A B)).charge e z =
      (identify g (oneRoot A)).charge e (fixAngles (B.image some) 1 (relative V z)) := by
    let f := fixAngles (B.image some) 1 (relative V z)
    change z (root A B (g.left e)) / z (root A B (g.right e)) =
      f (oneRoot A (g.left e)) / f (oneRoot A (g.right e))
    unfold f
    rw [at_vertex, at_vertex, div_div_div_cancel_right]
  simp only [XY.angleWeight, he]

/-- Exact identification, including empty patches. No normalizing
constant remains from the change to relative angles. -/
theorem tau_eq_fixed : τ g A B = fixed (identify g (oneRoot A)) none (B.image some) := by
  let H := XY.angleWeight (identify g (oneRoot A)).charge g.coupling 1
  let fix := fixAngles (B.image some) (1 : Option V → Circle)
  have hf : Continuous fix := continuous_curry _ (continuous_fixAngles _)
  have hw : Continuous fun z => H (fix z) :=
    (XY.continuous_angleWeight _ _ _).comp hf
  have ha : Continuous fun z => XY.re (fix z none) * H (fix z) :=
    (XY.continuous_re.comp ((continuous_apply none).comp hf)).mul hw
  have he (z : Option (Option V) → Circle) :
      (XY.evaluation none / XY.evaluation (some none) : XY.Charge (Option (Option V))) z =
        fix (relative V z) none := by
    change z none / z (some none) = _
    simp [fix, fixAngles, relative]
  rw [τ, XY.fourier, XY.coefficient, XY.partition, fixed, pinned, pinned]
  simp only [relative_weight, he]
  exact congrArg₂ (· / ·) (integral_relative ha) (integral_relative hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
