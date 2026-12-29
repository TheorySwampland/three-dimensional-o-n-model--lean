module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Cycle.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Path
import Mathlib.Tactic.Ring

/-! The inserted trace expands over periodic physical spin assignments. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Recovery.Plane.Balance.Heat.Board
open scoped Classical

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)

theorem core_product (p : d.Signs n 1) (u : d.Tables n) :
    coreWeight d n p u =
      (∏ _x : d.Site, Double.mass n) * (∏ x, d.edge n 0 none u x) * (∏ x, d.edge n 1 p u x) := by
  rw [← d.layer_product n p u]
  cases p with
  | none => exact (d.weight_eq n u.1 u.2).symm
  | some p =>
    rcases p with ⟨i,j⟩
    rw [← slice_marked d n i j u.1 u.2]
    simp only [Time.diagonal, slice, Finset.mul_sum]
    exact Finset.sum_congr (by ext; simp) fun r _ =>
      mul_mul_mul_comm (d.weight n u.1) _ (d.weight n u.2) _

theorem base_product (u v : d.Tables n) :
    base d n u v = ∏ a, Double.parallel n (d.row n u a) (d.row n v a) := by
  simp only [base, vertical_apply, Double.parallel, Finset.prod_mul_distrib]
  rfl

theorem cycle_eq {m : ℕ} [NeZero m] (p : Fin m → d.Signs n 1)
    (V : Fin m → d.Tables n → d.Tables n → ℂ) :
    cycle d n p V =
      ∑ U : Fin m → d.Tables n, ((d.cycle n p U) : ℂ) * ∏ t, V t (U t) (U (t+1)) := by
  rw [cycle, StatisticalMechanics.FixedCenter.Large.Fold.trace_ofFn]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, ← Complex.ofReal_prod]
  have h : (∏ t, coreWeight d n (p t) (U t) * base d n (U t) (U (t+1))) = d.cycle n p U := by
    rw [Double.cycle]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [core_product, base_product, Finset.prod_mul_distrib]
    ring
  rw [Finset.prod_mul_distrib] at h
  rw [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
