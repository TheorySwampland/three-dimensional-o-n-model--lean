module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial.Sweep
import Mathlib.Tactic.Ring

/-! Match each finite walk, including its two endpoint factors,
then sum the walks by the continuous propagator on the compact cube.
No positivity is required of the test left at the terminal site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial

open Function StatisticalMechanics Stiffness
open NonGaussian
open FixedCenter.Large.Wick (sweep sweep_const_mul sweep_zero walk path)
open Trail (Weight Radius Column lift hold)
open Exchange (matrix)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {q : Radius I} {c : ℝ} {F : (I → ℝ) → ℝ} {A : Weight I}

omit [DecidableEq I] in
theorem branch {a b : I → ℝ} {f : I → (I → ℝ) → ℝ} {B : Column I}
    (h : ∀ x, Reads q (a x) (f x) (B x)) :
    Reads q 1 (fun r => ∑ y, b y * (a y * f y r)) (∑ y, b y • B y) := by
  intro r hr hu
  simp only [one_mul,map_sum,map_smul,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [h y _ hr hu];ring

theorem move {G : (I → ℝ) → ℝ} {i : I} (h : Reads q 1 F A)
    (he : ∀ r, c * G r = 2*q.val i * F r) :
    Reads q c (sweep i G) (hold i A) := by
  intro r hr hu
  have hh := h.sweep i r hr hu
  rw [mul_one] at hh
  have eq := congrFun (congrArg (sweep i) (funext he)) r
  rw [sweep_const_mul,sweep_const_mul] at eq
  exact eq.trans hh

variable (g : NonGaussian.Bridge.Graph I E)

theorem jump {a : ℝ} {f : I → (I → ℝ) → ℝ} {B : Column I}
    (h : ∀ x, Reads q (2*Real.sqrt (q.val x)*a) (f x) (B x)) (x : I) :
    Reads q (2*Real.sqrt (q.val x)*a)
      (sweep x fun r => ∑ y, matrix g q x y * f y r) (Trail.step g B x) := by
  have hs : Trail.step g B x = hold x (∑ y, g.jump x y • B y) := by
    simp only [Trail.step_apply,map_sum,map_smul]
  rw [hs]
  refine move (branch (b := g.jump x) h) ?_
  intro r
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [matrix]
  calc
    _ = 2*(Real.sqrt (q.val x))^2 * (g.jump x y *
        (2*Real.sqrt (q.val y)*a*f y r)) := by ring
    _ = _ := by rw [Real.sq_sqrt (q.property.1 x)]

theorem pin (h : Reads q c F A) (i x : I) :
    Reads q (2*Real.sqrt (q.val x)*(Real.sqrt (q.val i)*c))
      (sweep x (Mark.pin F i x)) (Trail.stop i A x) := by
  rw [Trail.stop_apply]
  by_cases he : x = i
  · subst x
    have hx : Mark.pin F i i = F := funext fun _ => ite_eq_left rfl
    rw [hx,ite_eq_left rfl,show 2*Real.sqrt (q.val i)*(Real.sqrt (q.val i)*c) =
        2*q.val i*c by
      rw [← mul_assoc, mul_assoc 2,Real.mul_self_sqrt (q.property.1 i)]]
    exact h.sweep i
  have hx : Mark.pin F i x = fun _ => (0:ℝ) := funext fun _ => ite_eq_right he
  rw [hx,sweep_zero,ite_eq_right he]
  intro r _ _
  simp

theorem finite (h : Reads q c F A) (i : I) (n : ℕ) (x : I) :
    Reads q (2*Real.sqrt (q.val x)*(Real.sqrt (q.val i)*c))
      (walk (matrix g q) (Mark.pin F i) n x)
      ((Trail.step g ^ n) (Trail.stop i A) x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,walk]
    exact pin h i x
  | succ n ih =>
    rw [pow_succ',walk]
    exact jump g ih x

theorem line_sum (B : Column I) (x : I) (r : I → ℝ) :
    HasSum (fun n : ℕ => lift ((Trail.step g ^ n) B x) r)
      (lift (Trail.paths g B x) r) := by
  let ev : Column I →L[ℝ] Weight I := ContinuousLinearMap.proj x
  exact (((Trail.step_sum g).hasSum.mapL
    (ContinuousLinearMap.apply ℝ (Column I) B)).mapL ev).mapL
      (ContinuousMap.evalCLM ℝ (Trail.cap r))

theorem pinned (h : Reads q c F A) (x i : I) :
    Reads q (2*Real.sqrt (q.val x)*(Real.sqrt (q.val i)*c))
      (path (matrix g q) (Mark.pin F i) x) (Trail.line g x i A) := by
  intro r hr hu
  rw [path,← tsum_mul_left,Trail.line_apply]
  have hs := (line_sum g (Trail.stop i A) x (square q r)).mul_left (Predict.radius 2 r)
  refine Eq.trans (tsum_congr ?_) hs.tsum_eq
  exact fun n => finite g h i n x r hr hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial
