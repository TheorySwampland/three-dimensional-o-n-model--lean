module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Apply

/-! Multiplication by a scalar jet acts on both sides of the
evaluation of an operator jet. Multiplication by the parameter
defines the finite filtration of graph responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power

open UniqueCFT.Rigidity.Arc (Jet)
open Finset

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

def shift (t : Jet ℂ n) : Values n X →L[ℝ] Values n X :=
  ContinuousLinearMap.pi fun j => ∑ i, component j (t * basis n i) • ContinuousLinearMap.proj i

theorem shift_at (t : Jet ℂ n) (v : Values n X) (j : Index n) :
    shift t v j = ∑ i, component j (t * basis n i) • v i := by
  simp only [shift,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply]

theorem evaluate_sum (a : Index n → Jet ℂ n) (v : Values n X) (f : X →L[ℝ] ℝ) :
    evaluate (n := n) (fun j => ∑ i, component j (a i) • v i) f =
      ∑ i, f (v i) • a i := by
  simp only [evaluate,map_sum,map_smul,smul_eq_mul,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rhs; rw [← assemble (a i)]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun j _ => by rw [smul_smul,mul_comm]

theorem evaluate_shift (t : Jet ℂ n) (v : Values n X) (f : X →L[ℝ] ℝ) :
    evaluate (shift t v) f = t * evaluate v f := by
  rw [show shift t v = _ from funext (shift_at t v),evaluate_sum,evaluate,Finset.mul_sum]
  exact sum_congr rfl fun i _ => (mul_smul_comm ..).symm

theorem evaluate_pow (t : Jet ℂ n) (k : ℕ) (v : Values n X) (f : X →L[ℝ] ℝ) :
    evaluate ((shift t ^ k) v) f = t^k * evaluate v f := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_mul]
  | succ k ih =>
    rw [pow_succ',pow_succ' t,mul_assoc,← ih]
    exact evaluate_shift _ _ _

theorem shift_nil (n : ℕ) : (shift (X := X) (Jet.t ℂ n))^(n+1) = 0 := by
  refine ContinuousLinearMap.ext fun v => expand_ext fun f => ?_
  rw [evaluate_pow,Jet.t_nil,zero_mul,_root_.zero_apply]
  simp [evaluate]

theorem commute (A : Values n (X →L[ℝ] Y)) (t : Jet ℂ n) (v : Values n X) :
    shift t (apply A v) = apply A (shift t v) := by
  refine expand_ext fun f => ?_
  simp only [evaluate_shift,evaluate_apply,pair,Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem swap (A : Values n (X →L[ℝ] Y)) (v : Values n X) (f : Y →L[ℝ] ℝ) :
    evaluate (apply A v) f =
      ∑ j, basis n j * evaluate A (f.comp (ContinuousLinearMap.apply ℝ Y (v j))) := by
  rw [evaluate_apply]
  simp only [pair,evaluate,Finset.mul_sum,mul_smul_comm,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm]

theorem left (A : Values n (X →L[ℝ] Y)) (t : Jet ℂ n) (v : Values n X) :
    apply (shift t A) v = shift t (apply A v) := by
  refine expand_ext fun f => ?_
  simp only [evaluate_shift,swap,Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power
end
