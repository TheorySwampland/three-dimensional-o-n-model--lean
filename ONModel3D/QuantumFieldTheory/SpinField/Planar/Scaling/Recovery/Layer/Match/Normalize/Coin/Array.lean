module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Exchange
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! Differentiating a finite product law replaces one of its independent
draws by the signed derivative of that draw, keeping all the others. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open UniqueCFT.Report (Law)
open Recovery.Letter
open Finset Function

variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]

private theorem replace_mass (p : J → Law A) (j : J) (d : A → ℝ) (f : (J → A) → ℝ) :
    (∑ y : J → A, (∏ k ∈ univ.erase j, (p k).mass (y k)) * d (y j) * f y) =
      (Law.array p).mean (fun y => ∑ b, d b * f (update y j b)) := by
  let g (y : J → A) := d (y j) * f y / (p j).mass (y j)
  have he := Noise.exchange p j (p j) g
  rw [update_eq_self] at he
  refine Eq.trans ?_ (he.trans ?_)
  · unfold Law.mean
    refine sum_congr rfl fun y _ => ?_
    change _ = (∏ k, (p k).mass (y k)) * g y
    rw [← prod_erase_mul _ _ (mem_univ j),mul_assoc,mul_assoc]
    unfold g
    rw [mul_div_cancel₀ _ ((p j).positive _).ne']
  · refine congrArg (Law.array p).mean (funext fun y => ?_)
    unfold Law.mean
    exact sum_congr rfl fun b _ => by
      simp only [g,update_self,mul_div_cancel₀ _ ((p j).positive b).ne']

theorem array_deriv (p : ℝ → J → Law A) (d : J → A → ℝ)
    (hd : ∀ j b, HasDerivAt (fun t => (p t j).mass b) (d j b) 0) (f : (J → A) → ℝ) :
    HasDerivAt (fun t => (Law.array (p t)).mean f)
      (∑ j, (Law.array (p 0)).mean (fun y => ∑ b, d j b * f (update y j b))) 0 := by
  have h (y : J → A) := HasDerivAt.fun_finsetProd (u := univ)
    (f := fun j t => (p t j).mass (y j)) (f' := fun j => d j (y j)) (fun j _ => hd j _)
  refine (HasDerivAt.fun_sum (u := univ) (fun y _ => (h y).mul_const (f y))).congr_deriv ?_
  simp only [smul_eq_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => replace_mass (p 0) j (d j) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
