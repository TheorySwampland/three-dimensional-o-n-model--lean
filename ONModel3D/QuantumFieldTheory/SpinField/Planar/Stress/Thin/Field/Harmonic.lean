module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Even
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Arrow

/-! # The aligned maximum for the even part of a pinned density -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

namespace Field

namespace Harmonic

open XY.Current

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]

/-- Read the relative angle on two fixed sets, keeping Haar measure
on the remaining spins. -/
def eval (S T : Finset I) (z : Circle) : C(I → Circle, ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((complexIntegral I).comp (ContinuousMap.compCLM ℝ ℂ
    (⟨fixAngles (S ∪ T) (fixAngles S 1 (fun _ => z)),
      continuous_curry _ (continuous_fixAngles (S ∪ T))⟩ : C(I → Circle, I → Circle))))

def phase (S T : Finset I) (z : Circle) : I → Circle :=
  fixAngles (S ∪ T) (fixAngles S 1 (fun _ => z)) 1

omit [Fintype I] in
theorem phase_one (S T : Finset I) : phase S T 1 = 1 := by
  funext i
  simp [phase, fixAngles]

omit [Fintype I] in
theorem phase_neg (S T : Finset I) (z : Circle) :
    phase S T (-z) = phase S T (-1) * phase S T z := by
  funext i
  by_cases hs : i ∈ S
  · simp [phase, fixAngles, hs]
  by_cases ht : i ∈ T <;> simp [phase, fixAngles, hs, ht]

theorem eval_generating (S T : Finset I) (z : Circle) (q : E → XY.Charge I) (J : E → ℝ) :
    eval S T z (generating (XY.Current.direction q) (XY.Current.rate J)) =
    joint S T (XY.angleWeight q J 1) 1 (fun _ => z) := by
  change (∫ w, generating (XY.Current.direction q) (XY.Current.rate J)
    (fixAngles (S ∪ T) (fixAngles S 1 (fun _ => z)) w) ∂XY.product I).re = _
  simp only [generating_angle, integral_complex_ofReal, Complex.ofReal_re, joint, pinned]

open scoped Classical in
theorem eval_character (S T : Finset I) (z : Circle) (q : XY.Charge I) :
    eval S T z (complexTest q) =
      if cut (S ∪ T) q = 1 then XY.re (q (phase S T z)) else 0 := by
  change (∫ w, complexTest q
    (fixAngles (S ∪ T) (fixAngles S 1 (fun _ => z)) w) ∂XY.product I).re = _
  have he (w) : complexTest q (fixAngles (S ∪ T) (fixAngles S 1 (fun _ => z)) w) =
      complexTest (cut (S ∪ T) q) w * (q (phase S T z) : ℂ) := by
    rw [complexTest_apply, charge_fixAngles, Circle.coe_mul, complexTest_apply]
    rfl
  simp only [he, integral_mul_const, orthogonality]
  split <;> simp [XY.re]

theorem eval_pair (S T : Finset I) (z : Circle) (q : XY.Charge I) :
    eval S T z (complexTest q) + eval S T (-z) (complexTest q) ≤
      eval S T 1 (complexTest q) + eval S T (-1) (complexTest q) := by
  have hsq : (q (phase S T (-1)) : ℂ)^2 = 1 := by
    rw [sq, ← Circle.coe_mul, ← map_mul, ← phase_neg, neg_neg, phase_one, map_one, Circle.coe_one]
  have hr : XY.re (q (phase S T z)) ≤ 1 := Hole.re_interval _ |>.2
  rw [eval_character, eval_character, eval_character, eval_character, phase_one,
    phase_neg S T z, map_mul, map_one]
  split
  · unfold XY.re at *
    rw [Circle.coe_mul, Circle.coe_one]
    rcases sq_eq_one_iff.mp hsq with he | he <;> rw [he] <;> simp only
      [one_mul, neg_mul, Complex.neg_re, Complex.one_re] <;> linarith
  · exact le_rfl

theorem joint_max (S T : Finset I) (z : Circle) (q : E → XY.Charge I)
    {J : E → ℝ} (hJ : 0 ≤ J) :
    let f := fun a : Circle => joint S T (XY.angleWeight q J 1) 1 (fun _ => a)
    f z + f (-z) ≤ f 1 + f (-1) := by
  intro f
  have hs (w : Circle) :
      HasSum (fun m : Arrow E → ℕ => XY.Current.weight (XY.Current.rate J) m *
        eval S T w (complexTest (monomial (XY.Current.direction q) m))) (f w) := by
    have h := (eval S T w).hasSum (generating_series (XY.Current.direction q) (XY.Current.rate J))
    simpa only [map_smul, smul_eq_mul, eval_generating, f] using h
  refine le_of_tendsto_of_tendsto ((hs z).add (hs (-z))) ((hs 1).add (hs (-1))) ?_
  refine Eventually.of_forall fun _ => Finset.sum_le_sum fun m _ => ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (eval_pair S T z _) (XY.Current.weight_nonneg
    (XY.Current.rate_nonneg hJ) m)

end Harmonic

end Field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
