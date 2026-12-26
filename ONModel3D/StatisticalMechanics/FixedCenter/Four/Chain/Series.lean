module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Definition

/-! The biased directed-arrow expansion for arbitrary circle characters,
including products of all increments of one branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

open XY.Current (generating direction monomial sector insertion)
open Five.Angular (rate)
open Large.Plane (tableWeight shifted_eq)
open scoped ComplexConjugate

variable [Fintype E]

theorem generating_apply (q : E → XY.Charge V) (J t : E → ℝ) (x : V → Circle) :
    generating (direction q) (rate J t) x = tableWeight q J t x := by
  have he (A : C(V → Circle,ℂ)) : NormedSpace.exp A x = Complex.exp (A x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ x).continuous A
  rw [generating, he, ContinuousMap.sum_apply, Fintype.sum_prod_type, tableWeight]
  refine congrArg Complex.exp (sum_congr rfl fun e _ => ?_)
  have hn : direction q (e,false) x = (q e x)⁻¹ := rfl
  have hp : direction q (e,true) x = q e x := rfl
  rw [Fintype.sum_bool, shifted_eq]
  simp only [ContinuousMap.smul_apply, XY.Current.complexTest_apply, hp, hn,
    Circle.coe_inv_eq_conj, Complex.real_smul, rate, Five.Angular.bias,
    Bool.false_eq_true, ↓reduceIte]
  push_cast
  ring

theorem charge_net (q : E → XY.Charge V) (n : Flow E) :
    monomial (direction q) n = ∏ i, q i ^ Arrow.net n i := by
  rw [monomial, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  simp only [Fintype.prod_bool, direction, Bool.false_eq_true, ↓reduceIte,
    Arrow.net, zpow_sub, zpow_natCast, inv_pow]

theorem net_apply (q : E → XY.Charge V) (n : Flow E) (x : V → Circle) :
    monomial (direction q) n x = ∏ i, q i x ^ Arrow.net n i := by
  rw [charge_net]
  change XY.Current.evalHom x _ = _
  rw [map_prod]
  simp only [map_zpow]
  rfl

variable [Fintype V]

theorem hasSum_table (q : E → XY.Charge V) (J t : E → ℝ) :
    HasSum (sector (direction q) (rate J t) 1) (tablePartition q J t).re := by
  have h := XY.Current.hasSum_sector (direction q) (rate J t) 1
  rw [XY.Current.insertion_apply, show (fun x => XY.Current.complexTest (1 : XY.Charge V) x *
    generating (direction q) (rate J t) x) = tableWeight q J t by
      funext x; simp [generating_apply]] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
