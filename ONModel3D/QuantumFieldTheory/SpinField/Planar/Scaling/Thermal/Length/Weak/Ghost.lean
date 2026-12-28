module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! Use a ghost angle for the positive field. The physical graph
may already have loops, for instance after identifying the distant block.
A zero ghost radius removes the field without altering any physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian NonGaussian.Bridge
open FixedCenter.Large.Plane (charge charge_edge charge_site angleAverage_eq_mean re_point)
open Susceptibility.Average.Rotor (relative integral_relative)
open Ring.Patch (field magnet)

variable {V E : Type} [DecidableEq V] (g : Bridge.Graph V E) (S : Finset V) {t : ℝ}

/-- The vertex `none` represents a common axial field on `S`. -/
def ghost (ht : 0 ≤ t) : Bridge.Graph (Option V) (E ⊕ V) where
  left := Sum.elim (some ∘ g.left) some
  right := Sum.elim (some ∘ g.right) (fun _ => none)
  coupling := Sum.elim g.coupling (field S t)
  nonneg := Sum.rec g.nonneg (fun _ => ite_nonneg ht le_rfl)

/-- The radius table that deletes precisely the field. -/
def erase : Option V → ℝ
  | none => 0
  | some _ => 1

omit [DecidableEq V] in
theorem erase_nonneg : 0 ≤ (erase : Option V → ℝ) := by
  rintro (_ | x)
  · exact le_rfl
  exact zero_le_one

omit [DecidableEq V] in
theorem erase_le : (erase : Option V → ℝ) ≤ 1 := by
  rintro (_ | x)
  · exact zero_le_one
  exact le_rfl

variable [Fintype E] [Fintype V] (ht : 0 ≤ t)

theorem ghost_jump (x y : V) :
    (ghost g S ht).jump (some x) (some y) = g.jump x y := by
  rw [Prediction.jump_sum, Prediction.jump_sum, Fintype.sum_sum_type]
  simp [ghost]

theorem ghost_last (x : V) :
    (ghost g S ht).jump (some x) none = field S t x / 2 := by
  rw [Prediction.jump_sum, Fintype.sum_sum_type]
  simp [ghost]

private theorem relative_full (z : Option V → Circle) :
    let G := ghost g S ht
    XY.angleWeight G.charge G.coupling 1 z =
      XY.angleWeight (charge g.left g.right) (Sum.elim g.coupling (field S t)) 1
        (relative V z) := by
  have he (e : E ⊕ V) : (ghost g S ht).charge e z =
      charge g.left g.right e (relative V z) := by
    cases e with
    | inl e => exact (div_div_div_cancel_right _ _ _).symm
    | inr x => rfl
  simp only [XY.angleWeight, he]
  rfl

theorem response_ghost (x : V) :
    response (ghost g S ht) 1 (some x) none = magnet g x S t := by
  let W := XY.angleWeight (charge g.left g.right) (Sum.elim g.coupling (field S t)) 1
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hn : Continuous (fun u => XY.re (u x) * W u) :=
    (XY.continuous_re.comp (continuous_apply x)).mul hw
  have he (z : Option V → Circle) :
      (XY.evaluation (some x) / XY.evaluation none : XY.Charge (Option V)) z = relative V z x := rfl
  have h : response (ghost g S ht) 1 (some x) none =
      XY.angleAverage (charge g.left g.right) (Sum.elim g.coupling (field S t)) 1
        (fun u => XY.re (u x)) := by
    rw [response_one, XY.fourier, XY.coefficient, XY.partition, XY.angleAverage, XY.partition]
    simp only [relative_full, he]
    exact congrArg₂ (· / ·) (integral_relative hn) (integral_relative hw)
  rw [h, angleAverage_eq_mean]
  have hr (σ : V → Spin 2) : XY.re (XY.points V σ x) = (σ x).val 0 := re_point _
  simp only [hr]
  rfl

theorem relative_erase (q : Option V → ℝ) (z : Option V → Circle) :
    let G := ghost g S ht
    XY.angleWeight G.charge (G.weaken (erase * q)) 1 z =
      XY.angleWeight g.charge (g.weaken (q ∘ some)) 1 (relative V z) := by
  have he (e : E) : (ghost g S ht).charge (Sum.inl e) z =
      g.charge e (relative V z) := (div_div_div_cancel_right _ _ _).symm
  dsimp only
  rw [XY.angleWeight, Fintype.sum_sum_type]
  simp only [he]
  simp only [XY.angleWeight, Bridge.Graph.weaken, ghost, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Pi.mul_apply, erase, Real.sqrt_zero, one_mul, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Pi.one_apply]

theorem vacuum_erase (q : Option V → ℝ) :
    vacuum (ghost g S ht) (erase * q) = vacuum g (q ∘ some) := by
  rw [vacuum, vacuum, XY.partition, XY.partition]
  simp only [relative_erase]
  exact integral_relative (XY.continuous_angleWeight _ _ _)

theorem response_erase (q : Option V → ℝ) (x y : V) :
    response (ghost g S ht) (erase * q) (some x) (some y) =
      response g (q ∘ some) x y := by
  let W := XY.angleWeight g.charge (g.weaken (q ∘ some)) 1
  let p := XY.evaluation x / XY.evaluation y
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hn : Continuous (fun u => XY.re (p u) * W u) :=
    (XY.continuous_re.comp (map_continuous p)).mul hw
  have he (z : Option V → Circle) :
      (XY.evaluation (some x) / XY.evaluation (some y) : XY.Charge (Option V)) z =
        p (relative V z) := (div_div_div_cancel_right _ _ _).symm
  rw [response, response, Pi.mul_apply, Pi.mul_apply, erase, erase, one_mul, one_mul]
  refine congrArg (Real.sqrt (q (some x)) * Real.sqrt (q (some y)) * ·) ?_
  rw [XY.fourier, XY.fourier, XY.coefficient, XY.coefficient, XY.partition, XY.partition]
  simp only [relative_erase, he]
  exact congrArg₂ (· / ·) (integral_relative hn) (integral_relative hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
