module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Diagonal
import Mathlib.Tactic

/-! Choose the second diagonal index with reversed orientation to match the positive transverse shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

def chart (L : ℕ+) : Fin L.val × Fin L.val ≃ Square L where
  toFun p := ![-ZMod.finEquiv L.val p.1, ZMod.finEquiv L.val p.2]
  invFun z := ((ZMod.finEquiv L.val).symm (-z 0), (ZMod.finEquiv L.val).symm (z 1))
  left_inv p := by simp
  right_inv z := by funext i; fin_cases i <;> simp

theorem chart_first (i z : Fin L.val) :
    chart L (i+1,z) + Diagonal.delta L 1 = chart L (i,z) := by
  funext j
  fin_cases j <;> simp [chart, Diagonal.delta]

theorem chart_second (i z : Fin L.val) :
    chart L (i,z+1) = chart L (i,z) + Pi.single 1 1 := by
  funext j
  fin_cases j <;> simp [chart]

def rows (P : Type) (L : ℕ+) : Diagonal.Row P L ≃ Row P L.val L.val :=
  ((chart L).symm.arrowCongr (Equiv.refl P)).trans (Equiv.curry _ _ _)

theorem rows_apply (s : Diagonal.Row P L) (i z : Fin L.val) :
    rows P L s i z = s (chart L (i,z)) := rfl

theorem prod_chart (f : Square L → ℝ) :
    (∏ p, f p) = ∏ i, ∏ z, f (chart L (i,z)) := by
  rw [← (chart L).prod_comp f, Fintype.prod_prod_type]

theorem sum_chart (f : Square L → ℝ) :
    (∑ p, f p) = ∑ i, ∑ z, f (chart L (i,z)) := by
  rw [← (chart L).sum_comp f, Fintype.sum_prod_type]

variable (β : ℝ) (x : P → Spin N) (w : P → ℝ)

def edge (a b : P) : ℝ := Real.exp (β / 2 * ⟪(x a).val, (x b).val⟫_ℝ)

theorem edge_symm (a b : P) : edge β x a b = edge β x b a := by
  rw [edge, edge, real_inner_comm]

theorem vertical_rows (s : Diagonal.Row P L) :
    vertical w (edge β x) (rows P L s) =
      Diagonal.weight w s * Real.exp (β / 2 * Diagonal.rung x s) := by
  rw [Diagonal.weight, prod_chart, Diagonal.rung, sum_chart]
  simp only [vertical, rows_apply, Finset.prod_mul_distrib, edge, chart_second,
    ← Real.exp_sum, ← Finset.mul_sum]

theorem across_rows (s t : Diagonal.Row P L) :
    across (edge β x) (rows P L s) (rows P L t) =
      Real.exp (β / 2 * Diagonal.bridge x s t) := by
  rw [Diagonal.bridge, sum_chart]
  simp only [across, rows_apply, link, edge, ← Real.exp_sum,
    ← Finset.mul_sum, ← Real.exp_add, ← mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 3
  refine Fintype.sum_equiv (Equiv.addRight (1 : Fin L.val)) _ _ fun i => ?_
  simp only [Equiv.coe_addRight, chart_first]

theorem Q_rows (s t : Diagonal.Row P L) :
    Q w (edge β x) L.val L.val (rows P L s) (rows P L t) = Diagonal.Q L β x w s t := by
  rw [Q, Matrix.of_apply, vertical_rows, vertical_rows, across_rows, Diagonal.Q, Matrix.of_apply]
  rw [mul_mul_mul_comm, mul_assoc, ← Real.exp_add, sq, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

variable [Fintype P] [DecidableEq P]

theorem trace_Z (k : ℕ) [NeZero k] (L : ℕ+) :
    ((Diagonal.D L β x w)^k).trace = Z w (edge β x) k L.val L.val := by
  rw [Diagonal.D, diagonal, trace_gram, trace_gram]
  let e := (Equiv.refl (Fin k)).arrowCongr (rows P L)
  refine Fintype.sum_equiv e _ _ fun s => Fintype.sum_equiv e _ _ fun t =>
    Finset.prod_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (Q_rows β x w (s i) (t i)).symm
    (Q_rows β x w (s (i+1)) (t i)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
