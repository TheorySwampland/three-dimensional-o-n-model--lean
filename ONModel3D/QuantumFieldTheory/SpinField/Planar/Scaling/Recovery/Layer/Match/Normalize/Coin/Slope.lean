module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Regular
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The derivative of a probability entry in a direction is a sum of
conditional secants. Each coordinate averages over its repeated draws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open UniqueCFT.Report (Law)
open Recovery.Letter
open Recovery.Letter.Harmonic (gain rule trial estimate)
open Function Finset

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {n : ℕ} {s : ℝ}

private theorem flat (x : I → ℝ) (f : (Fin n → I → Bool) → ℝ) :
    (trial n s x).mean f =
      (Law.array fun j : Fin n × I => gain.coin (s*x j.2)).mean (fun y => f (curry y)) := by
  refine Fintype.sum_equiv (Equiv.curry (Fin n) I Bool).symm _ _ fun y => ?_
  change (∏ k, ∏ i, (gain.coin (s*x i)).mass (y k i)) * f y =
    (∏ j : Fin n × I, (gain.coin (s*x j.2)).mass (y j.1 j.2)) * f y
  rw [Fintype.prod_prod_type]

private theorem coin_deriv (s x v : ℝ) (b : Bool) :
    HasDerivAt (fun t : ℝ => (gain.coin (s*(x+t*v))).mass b)
      (Tag.sign b * (s/8*Real.cos (s*x)*v)) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x).const_mul s
  refine ((((h.sin.const_mul gain.val).const_mul (Tag.sign b)).const_add 1).div_const 2).congr_deriv ?_
  simp only [gain,zero_mul,add_zero]
  ring

def slope (f : (I → ℝ) → ℝ) (s : ℝ) (j : Fin n × I) (y : Fin n → I → Bool) :=
  (f (force s j y true) - f (force s j y false)) / gap n s

def column (f : (I → ℝ) → ℝ) (s : ℝ) (x : I → ℝ) (j : Fin n × I) :=
  Real.cos (s*x j.2) * (trial n s x).mean (slope f s j)

theorem direction (T : (I → ℝ) → Law A) (hn : 0 < n) (hs : 0 < s) (a : A) (x v : I → ℝ) :
    fderiv ℝ (fun z => (rule T n s z).mass a) x v =
      ∑ j : Fin n × I, column (fun z => (T z).mass a) s x j * (v j.2 / n) := by
  let p (t : ℝ) (j : Fin n × I) := gain.coin (s*(x+t • v) j.2)
  let d (j : Fin n × I) (b : Bool) := Tag.sign b * (s/8*Real.cos (s*x j.2)*v j.2)
  let f (z : I → ℝ) := (T z).mass a
  have h := array_deriv p d (fun j b => coin_deriv s (x j.2) (v j.2) b)
    (fun y => f (estimate s (curry y)))
  have ht : HasDerivAt (fun t : ℝ => (rule T n s (x+t • v)).mass a)
      (fderiv ℝ (fun z => (rule T n s z).mass a) x v) 0 :=
    (Harmonic.analytic T n s a x).differentiableAt.hasFDerivAt.hasLineDerivAt v
  have hline : (fun t : ℝ => (rule T n s (x+t • v)).mass a) =
      fun t => (Law.array (p t)).mean (fun y => f (estimate s (curry y))) :=
    funext fun t => flat (s := s) (x+t • v) (fun y => f (estimate s y))
  rw [hline] at ht
  refine (ht.unique h).trans ?_
  have hp : 0 < (n:ℝ) := by positivity
  refine sum_congr rfl fun j _ => ?_
  rw [column,← Law.mean_const_mul,← Law.mean_mul_const,flat]
  have h₀ : p 0 = fun j : Fin n × I => gain.coin (s*x j.2) := by simp [p]
  rw [h₀]
  refine congrArg (Law.array _).mean (funext fun y => ?_)
  simp only [Fintype.sum_bool,d,Tag.sign,ite_true,Bool.false_eq_true,ite_false,
    slope,force,uncurry_curry,gap,f]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
end
