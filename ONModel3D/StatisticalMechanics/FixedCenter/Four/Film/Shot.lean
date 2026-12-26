module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Still
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Definition

/-! In absolute leaf angles, the one-step density is the product of the
profile density and the two-plane angular weight used at a single time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable (G : Graph N V E)

theorem charge_single (θ : Table V E → Circle) (l : Bool) (a : Chain.Bond E 1) :
    Chain.χ G.u G.v a (fun j => angles θ (l,j)) =
      Word.graph G (l,Chain.single E a) θ := by
  have h := Chain.single_apply G.u G.v a (Chain.angleDiff (fun v => θ (l,v)))
  rw [Chain.leafAngle_diff] at h
  exact h

theorem strength_single (s : ℝ) (p : Profile N V E) (l : Bool) (a : Chain.Bond E 1) :
    Chain.strength (terminal G (single p) l) (rate s (single p) l) a =
      Word.rates G s p (l, Chain.single E a) := by
  rw [terminal_single, rate_single, ← Chain.single_strength]
  rfl

variable [Fintype E]

theorem table_single (s : ℝ) (p : Profile N V E) (θ : Table V E → Circle) (l : Bool) :
    table G s (single p) l 0 (fun j => angles θ (l,j)) =
      (Real.exp (∑ a, Word.rates G s p (l,a) * XY.re (Word.graph G (l,a) θ)) : ℂ) := by
  rw [table, Chain.bias_zero, Large.Plane.tableWeight, Complex.ofReal_exp, Complex.ofReal_sum,
    ← (Chain.single E).sum_comp]
  refine congrArg Complex.exp (sum_congr rfl fun a _ => ?_)
  simp [Large.Plane.shifted, charge_single, strength_single]

theorem angular_single (s : ℝ) (p : Profile N V E) (θ : Table V E → Circle) :
    table G s (single p) true 0 (fun j => angles θ (true,j)) *
      table G s (single p) false 0 (fun j => angles θ (false,j)) =
        (XY.angleWeight (Word.graph G) (Word.rates G s p) 1 θ : ℂ) := by
  rw [table_single, table_single, ← Complex.ofReal_mul, ← Real.exp_add, XY.angleWeight]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Pi.one_apply, mul_one]

variable [Fintype V]

theorem sceneDensity_shot {s : ℝ} (hs : 0 < s) (p : Profile N V E) (θ : Table V E → Circle) :
    G.sceneDensity s (G.shot p θ) = View.joint G s p θ := by
  have h := factor G hs (single p) (angles θ) 0
  rw [boost_zero, mul_one, film_single, pathDensity_still, radial_single, mul_assoc,
    angular_single, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
