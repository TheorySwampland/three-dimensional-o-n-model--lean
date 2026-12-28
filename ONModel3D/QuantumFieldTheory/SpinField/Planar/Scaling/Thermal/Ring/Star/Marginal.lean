module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Attach
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Bounds

/-! A positive tilt on the remote set cancels upon conditioning there.
Monotonicity of aligned marginals then controls every nonnegative test
on the near set without taking any large-coupling limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Lattice.Certificate (score continuous_weight)
open Lattice.Certificate renaming weight → starWeight

open Twist (fixAngles pinned given marginal starCoupling)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {A B : Finset I} {a b : I} {C : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem weight_depends (ha : a ∈ A) (t : ℝ) {z y : I → Circle}
    (h : ∀ i ∈ A, z i = y i) : starWeight A a t z = starWeight A a t y := by
  apply congrArg (fun r => Real.exp (t * r))
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi, h a ha]

private theorem tilt_pinned {W : (I → Circle) → ℝ} (hb : b ∈ B) {U : Finset I}
    (hu : B ⊆ U) (t : ℝ) (z : I → Circle) :
    pinned U (fun y => W y * starWeight B b t y) z = pinned U W z * starWeight B b t z := by
  rw [pinned, pinned, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => congrArg (_ * ·) ?_)
  exact weight_depends hb t fun i hi => ite_eq_left (hu hi)

theorem tilt_given (hd : Disjoint A B) (hb : b ∈ B)
    (W : (I → Circle) → ℝ) (t : ℝ) (x z : I → Circle) :
    given A B (fun y => W y * starWeight B b t y) x z = given A B W x z := by
  have he : starWeight B b t (fixAngles A x z) = starWeight B b t z :=
    weight_depends hb t fun i hi => ite_eq_right (Finset.disjoint_right.mp hd hi)
  rw [given, given, Twist.joint, Twist.joint,
    tilt_pinned hb Finset.subset_union_right, tilt_pinned hb (Finset.Subset.refl B), he,
    mul_div_mul_right _ _ (show starWeight B b t z ≠ 0 from (Real.exp_pos _).ne')]

/-- An aligned estimate uniform in the outside angles bounds every
interior marginal after adding a ferromagnetic star outside. -/
theorem tilt_marginal (q : E → XY.Charge I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hd : Disjoint A B) (hb : b ∈ B) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ y, given A B (XY.angleWeight q J 1) 1 y ≤ C * marginal A (XY.angleWeight q J 1) 1)
    (z : I → Circle) :
    marginal A (fun y => XY.angleWeight q J 1 y * starWeight B b t y) z ≤
      C * marginal A (XY.angleWeight q J 1) z := by
  have hL (e) : 0 ≤ starCoupling B J 0 e := by
    cases e with
    | inl i => exact hJ i
    | inr => exact le_rfl
  have hU (e) : starCoupling B J 0 e ≤ starCoupling B J t e := by
    cases e with
    | inl => exact le_rfl
    | inr => exact ht
  have h := Twist.marginal_ratio A (attach q B b) hL hU z
  rw [attach_zero, funext (attach_weight q J B b t)] at h
  have hw := XY.continuous_angleWeight q J 1
  have hw' := hw.fun_mul (continuous_weight B b t)
  have hm := Twist.marginal_le_of_given hd hw'
    (fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) 1
    (fun y => (tilt_given hd hb _ t 1 y).le.trans (hp y))
  have ha := Twist.marginal_pos A hw (fun _ => Real.exp_pos _)
  apply le_of_mul_le_mul_right _ (ha 1)
  exact h.trans ((mul_le_mul_of_nonneg_right hm (ha z).le).trans_eq (mul_right_comm _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star
