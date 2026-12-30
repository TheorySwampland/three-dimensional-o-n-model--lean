module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Finite
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Express spins relative to the common exterior spin. Inverting the
common spin at the same time makes the change of variables involutive.
It preserves the uniform prior and converts the extra bonds into a
nonnegative axial field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open NonGaussian.Threshold (betaChi_pos)
open Current.Twist (graph action)
open scoped InnerProductSpace

variable {I : Type} [DecidableEq I] (o : I)

def relativeAngle : (I → Circle) →* (I → Circle) where
  toFun z i := if i = o then (z o)⁻¹ else z i / z o
  map_one' := by ext i; simp
  map_mul' z w := by
    funext i
    by_cases hi : i = o
    · simp [hi,mul_comm]
    · simp [hi,mul_div_mul_comm]

theorem continuous_relativeAngle : Continuous (relativeAngle o) := by
  apply continuous_pi
  intro i
  change Continuous fun z : I → Circle => if i = o then (z o)⁻¹ else z i / z o
  by_cases hi : i = o
  · simp only [hi,ite_true]
    exact (continuous_apply o).inv
  · simp only [ite_eq_right hi]
    exact (continuous_apply i).div' (continuous_apply o)

theorem relativeAngle_twice : Function.Involutive (relativeAngle o) := by
  intro z
  funext i
  by_cases hi : i = o <;> simp [relativeAngle,hi]

def relativeSpin (σ : I → Spin 2) : I → Spin 2 :=
  (XY.points I).symm (relativeAngle o (XY.points I σ))

theorem continuous_relativeSpin : Continuous (relativeSpin o) :=
  (XY.points I).symm.continuous.comp ((continuous_relativeAngle o).comp (XY.points I).continuous)

theorem relativeSpin_twice : Function.Involutive (relativeSpin o) := by
  intro σ
  rw [relativeSpin,relativeSpin,Homeomorph.apply_symm_apply,relativeAngle_twice o,
    Homeomorph.symm_apply_apply]

theorem relativeSpin_point (σ : I → Spin 2) {i : I} (hi : i ≠ o) :
    XY.point (relativeSpin o σ i) = XY.point (σ i) / XY.point (σ o) := by
  change XY.point (XY.point.symm (relativeAngle o (XY.points I σ) i)) = _
  rw [Homeomorph.apply_symm_apply]
  exact ite_eq_right hi

theorem relativeSpin_preserving [Fintype I] :
    MeasurePreserving (relativeSpin o) (LeeYang.prior I 2) (LeeYang.prior I 2) := by
  have hp : MeasurePreserving (relativeAngle o) (XY.product I) (XY.product I) :=
    MonoidHom.measurePreserving (continuous_relativeAngle o) (relativeAngle_twice o).surjective rfl
  have h := XY.points_preserving I
  exact (MeasurePreserving.symm (XY.points I).toMeasurableEquiv h).comp (hp.comp h)

variable {Λ : Finset Site} {o : ↥Λ} {h : ↥Λ → ℝ}

/-- The common spin has no lattice bonds and carries no field. -/
structure Isolated (o : ↥Λ) (h : ↥Λ → ℝ) : Prop where
  zero : h o = 0
  left : ∀ e, (graph Λ).left e ≠ o
  right : ∀ e, (graph Λ).right e ≠ o

theorem ghost_action (ho : Isolated o h) (hh : 0 ≤ h) (σ : Pattern 2 Λ) :
    density (ghost betaChi_pos.le o hh) 1 σ = Real.exp (action Λ h (relativeSpin o σ)) := by
  rw [ghost_density,density,Graph.weaken_one,action,Stiffness.Slab.act,Real.exp_add]
  refine congrArg₂ (· * ·) (congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_))
    (congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_))
  · change (graph Λ).coupling e * ⟪(σ ((graph Λ).left e)).val,(σ ((graph Λ).right e)).val⟫_ℝ = _
    rw [XY.inner_eq,XY.inner_eq,relativeSpin_point o σ (ho.left e),
      relativeSpin_point o σ (ho.right e),div_div_div_cancel_right]
  · by_cases hi : i = o
    · rw [hi,ho.zero,zero_mul,zero_mul]
    rw [XY.inner_eq,← FixedCenter.Large.Plane.re_point,relativeSpin_point o σ hi]

theorem ghost_vacuum (ho : Isolated o h) (hh : 0 ≤ h) :
    vacuum (ghost betaChi_pos.le o hh) 1 = LeeYang.partition (action Λ h) := by
  rw [← integral_density,LeeYang.partition]
  simp only [ghost_action ho hh]
  exact (relativeSpin_preserving o).integral_comp
    ((continuous_relativeSpin o).measurableEmbedding (relativeSpin_twice o).injective)
    (fun σ => Real.exp (action Λ h σ))

theorem ghost_mean (ho : Isolated o h) (hh : 0 ≤ h) (F : Pattern 2 Λ → ℝ) :
    (∫ σ, F (relativeSpin o σ) ∂(pattern (ghost betaChi_pos.le o hh)).toMeasure) =
      LeeYang.mean (action Λ h) F := by
  rw [integral_pattern,ghost_vacuum ho hh,LeeYang.mean]
  simp only [ghost_action ho hh]
  exact congrArg (· / _) ((relativeSpin_preserving o).integral_comp
    ((continuous_relativeSpin o).measurableEmbedding (relativeSpin_twice o).injective)
    (fun σ => F σ * Real.exp (action Λ h σ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
