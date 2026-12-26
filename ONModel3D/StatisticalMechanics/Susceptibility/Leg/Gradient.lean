module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Expansion

/-! In the XY expansion with one positive and one negative insertion, a
gradient bias contributes exactly the height difference of the two ends.
This is the conservation step of neutrality/tile before (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg

open Finset PhaseDiagram
open XY.Current (Arrow monomial monomial_apply sector generating insertion hasSum_sector)
open FixedCenter.Five.Angular (bias rate character tip Flow)

variable {V E : Type}

def gradient (u v : E → V) (g : V → ℝ) (e : E) : ℝ := g (v e) - g (u e)

def pair (x y : V) : XY.Charge V := XY.evaluation x / XY.evaluation y

theorem direction_eval (u v : E → V) (g : V → ℝ) (t : ℝ) (a : Arrow E) :
    character u v a (fun z => Circle.exp (t * g z)) =
      Circle.exp (t * bias (gradient u v g) a) := by
  change Circle.exp (t * g (tip u v a)) / Circle.exp (t * g (tip v u a)) = _
  rw [← Circle.exp_sub]
  refine congrArg _ ?_
  rcases a with ⟨e,b⟩
  cases b <;> simp [gradient, tip, bias] <;> ring

theorem exp_sum {D : Type} (s : Finset D) (f : D → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, Circle.exp_add, ih]

variable [Fintype E]

theorem monomial_eval (u v : E → V) (g : V → ℝ) (m : Flow E) (t : ℝ) :
    monomial (character u v) m (fun z => Circle.exp (t * g z)) =
      Circle.exp (t * ∑ a, m a * bias (gradient u v g) a) := by
  rw [monomial_apply, Finset.mul_sum, exp_sum]
  refine prod_congr rfl fun a _ => ?_
  rw [direction_eval, mul_left_comm, Circle.exp_natCast_mul]

/-- An open current pays the height difference even in the presence of winding
or repeated edges. -/
theorem conservation {u v : E → V} {m : Flow E} {x y : V}
    (hm : pair x y * monomial (character u v) m = 1) (g : V → ℝ) :
    ∑ a, m a * bias (gradient u v g) a = g y - g x := by
  let d := ∑ a, m a * bias (gradient u v g) a
  have he (t : ℝ) : Circle.exp (t * (g x - g y + d)) = 1 := by
    have h : Circle.exp (t * g x) / Circle.exp (t * g y) *
        monomial (character u v) m (fun z => Circle.exp (t * g z)) = 1 := by
      change (pair x y * monomial (character u v) m) (fun z => Circle.exp (t * g z)) = 1
      rw [hm]
      rfl
    rw [mul_add, Circle.exp_add, mul_sub, Circle.exp_sub]
    rw [monomial_eval] at h
    exact h
  have h0 : g x - g y + d = 0 := by
    by_contra h
    have hz := he (Real.pi / (g x - g y + d))
    rw [div_mul_cancel₀ _ h] at hz
    exact Circle.exp_pi_ne_one hz
  change d = g y - g x
  linarith only [h0]

theorem weight_bias (A t : E → ℝ) (m : Flow E) :
    XY.Current.weight (rate A t) m = Real.exp (∑ a, m a * bias t a) * XY.Current.weight (rate A 0) m := by
  have h0 (a : Arrow E) : bias (0 : E → ℝ) a = 0 := by simp [bias]
  rw [XY.Current.weight, XY.Current.weight, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [rate, rate, h0, Real.exp_zero, mul_one, mul_pow, Real.exp_natCast_mul]
  ring

theorem sector_bias (u v : E → V) (A : E → ℝ) (g : V → ℝ) (x y : V) (m : Flow E) :
    sector (character u v) (rate A (gradient u v g)) (pair x y) m =
      Real.exp (g y - g x) * sector (character u v) (rate A 0) (pair x y) m := by
  by_cases hm : pair x y * monomial (character u v) m = 1
  · simp only [sector, ite_eq_left hm, weight_bias A (gradient u v g), conservation hm]
  · simp only [sector, ite_eq_right hm, mul_zero]

variable [Fintype V]

theorem insertion_gradient (u v : E → V) (A : E → ℝ) (g : V → ℝ) (x y : V) :
    insertion (pair x y) (generating (character u v) (rate A (gradient u v g))) =
      Real.exp (g y - g x) * insertion (pair x y) (generating (character u v) (rate A 0)) := by
  refine (hasSum_sector _ _ _).unique ?_
  exact ((hasSum_sector _ _ _).mul_left (Real.exp (g y - g x))).congr_fun
    (fun m => sector_bias u v A g x y m)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg
end
