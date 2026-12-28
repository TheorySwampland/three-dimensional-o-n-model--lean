module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Marginal

/-! An arbitrary nonnegative interior readout, with a finite exterior star. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Lattice.Certificate (score continuous_weight)
open Lattice.Certificate renaming weight → starWeight

open Twist (given marginal)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {A B : Finset I} {a b : I} {C : ℝ}
    {W F : (I → Circle) → ℝ}

private theorem reduce (hW : Continuous W) (hF : Continuous F)
    (hd : ∀ z w, (∀ i ∈ A, z i = w i) → F z = F w) :
    (∫ z, F z * marginal A W z ∂XY.product I) =
      (∫ z, F z * W z ∂XY.product I) / (∫ z, W z ∂XY.product I) := by
  simp only [marginal, ← mul_div_assoc]
  rw [integral_div, Twist.integral_pinned A hW hF hd]

theorem tilted_read (hW : Continuous W) (hw : ∀ z, 0 < W z)
    {G : (I → Circle) → ℝ} (hG : Continuous G) (hg : ∀ z, 0 < G z)
    (hF : Continuous F) (hf : ∀ z, 0 ≤ F z)
    (hd : ∀ z w, (∀ i ∈ A, z i = w i) → F z = F w)
    (hc : ∀ z, marginal A (fun x => W x * G x) z ≤ C * marginal A W z) :
    (∫ z, F z * G z * W z ∂XY.product I) / (∫ z, W z ∂XY.product I) ≤
      C * (((∫ z, F z * W z ∂XY.product I) / (∫ z, W z ∂XY.product I)) *
        ((∫ z, G z * W z ∂XY.product I) / (∫ z, W z ∂XY.product I))) := by
  have hi {V : (I → Circle) → ℝ} (hv : Continuous V) :
      Integrable (fun z => F z * marginal A V z) (XY.product I) :=
    (hF.mul ((Twist.continuous_pinned A hv).div_const _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm := integral_mono (hi (hW.fun_mul hG)) ((hi hW).const_mul C)
    (fun z => (mul_le_mul_of_nonneg_left (hc z) (hf z)).trans_eq (mul_left_comm _ _ _))
  rw [integral_const_mul, reduce (hW.fun_mul hG) hF hd, reduce hW hF hd] at hm
  have hp := Twist.total_pos (hW.fun_mul hG) (fun z => mul_pos (hw z) (hg z))
  simp only [mul_assoc, mul_comm (G _) (W _)]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mp hm) (Twist.total_pos hW hw).le

theorem pair_le (q : E → XY.Charge I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hd : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (s : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ y, given A B (XY.angleWeight q J 1) 1 y ≤ C * marginal A (XY.angleWeight q J 1) 1) :
    XY.angleAverage q J 1 (fun z => starWeight A a s z * starWeight B b t z) ≤
      C * (XY.angleAverage q J 1 (starWeight A a s) * XY.angleAverage q J 1 (starWeight B b t)) :=
  tilted_read (XY.continuous_angleWeight q J 1) (fun _ => Real.exp_pos _)
    (continuous_weight B b t) (fun _ => Real.exp_pos _)
    (continuous_weight A a s) (fun _ => (Real.exp_pos _).le)
    (fun _ _ h => weight_depends ha s h) (tilt_marginal q hJ hd hb ht hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star
