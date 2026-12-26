module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Ghost

/-! Passing to angles relative to the ghost preserves the product Haar law.
This identifies the conditional model with the bridge graph at all radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory PhaseDiagram
open FixedCenter.Large.Plane (charge)
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge

namespace Rotor

variable {V E : Type} (R : Rotor V E)

/-- The physical angle measured from the common ghost angle. -/
def relative (V : Type) : (Option V → Circle) →* (V → Circle) where
  toFun z x := z (some x) / z none
  map_one' := by ext; simp
  map_mul' := by
    intro z w
    funext x
    exact (div_mul_div_comm _ _ _ _).symm

theorem relative_surjective (V : Type) : Function.Surjective (relative V) := by
  intro z
  refine ⟨fun a => a.elim 1 z, ?_⟩
  funext x
  exact div_one _

theorem continuous_relative (V : Type) : Continuous (relative V) :=
  continuous_pi fun x => (continuous_apply (some x)).div' (continuous_apply none)

/-- Keep the squared radii as parameters even when a radius vanishes. -/
def weaken (q : V → ℝ) : Rotor V E where
  u := R.u
  v := R.v
  J := R.base.weaken q
  f x := R.f x * Real.sqrt (q x)
  off := R.off
  ferro := R.base.weaken_nonneg q
  field x := mul_nonneg (R.field x) (Real.sqrt_nonneg (q x))

@[simp] theorem weaken_one : R.weaken 1 = R := by
  have h : (fun x => R.f x * Real.sqrt ((1 : V → ℝ) x)) = R.f := by funext x; simp
  unfold weaken
  simp only [Bridge.Graph.weaken_one, h]
  rfl

theorem rate_weaken (q : V → ℝ) : R.graph.weaken (extend q) = (R.weaken q).rate := by
  funext e
  cases e with
  | inl e => rfl
  | inr x => simp [graph, rate, weaken, Bridge.Graph.weaken]

theorem charge_relative (z : Option V → Circle) (e : E ⊕ V) :
    R.graph.charge e z = charge R.u R.v e (relative V z) := by
  cases e with
  | inl e => exact (div_div_div_cancel_right _ _ _).symm
  | inr x => rfl

variable [Fintype V] [Fintype E]

theorem relative_preserving (V : Type) [Fintype V] :
    MeasurePreserving (relative V) (XY.product (Option V)) (XY.product V) :=
  MonoidHom.measurePreserving (continuous_relative V) (relative_surjective V) (by simp)

omit [Fintype E] in
theorem integral_relative {F : (V → Circle) → ℝ} (hF : Continuous F) :
    (∫ z, F (relative V z) ∂XY.product (Option V)) = ∫ z, F z ∂XY.product V := by
  have h := relative_preserving V
  rw [← integral_map h.aemeasurable hF.aestronglyMeasurable, h.map_eq]

theorem weight_relative (q : V → ℝ) (z : Option V → Circle) :
    XY.angleWeight R.graph.charge (R.graph.weaken (extend q)) 1 z =
      XY.angleWeight (charge R.u R.v) (R.weaken q).rate 1 (relative V z) := by
  simp only [XY.angleWeight, charge_relative, rate_weaken]

theorem vacuum_relative (q : V → ℝ) :
    vacuum R.graph (extend q) = XY.partition (charge R.u R.v) (R.weaken q).rate 1 := by
  simp only [vacuum, XY.partition, weight_relative]
  exact integral_relative (XY.continuous_angleWeight _ _ _)

theorem fourier_relative (q : V → ℝ) (P : XY.Charge (Option V)) (p : XY.Charge V)
    (he : ∀ z, P z = p (relative V z)) :
    XY.fourier R.graph.charge (R.graph.weaken (extend q)) P = (R.weaken q).read p := by
  rw [XY.fourier, read, XY.fourier]
  refine congrArg₂ (· / ·) ?_ (R.vacuum_relative q)
  simp only [XY.coefficient, he, weight_relative]
  exact integral_relative ((XY.continuous_re.comp (map_continuous p)).fun_mul
    (XY.continuous_angleWeight _ _ _))

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
