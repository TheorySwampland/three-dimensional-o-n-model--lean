module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Chart
import Mathlib.Tactic

/-! The two signed diagonal charts give the same periodic energy and the same weighted grid trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

open FixedCenter.Large (prismMap)
open FixedCenter.Large.Fold (prismMap_zero prismMap_one prismMap_two sum_half)

theorem signed_energy (rev : Bool) (σ : Site L → Spin N) :
    torusEnergy (prismMap L.val L.val) σ =
      ∑ u : Site L, (⟪(σ u).val, (σ (u + (1,0,0))).val⟫_ℝ +
        ⟪(σ u).val, (σ (u + (0,sign rev 1,0))).val⟫_ℝ +
        ⟪(σ u).val, (σ (u + (0,0,1))).val⟫_ℝ) := by
  simp only [torusEnergy, Fin.sum_univ_three, prismMap_zero, prismMap_one, prismMap_two,
    Finset.sum_add_distrib]
  cases rev with
  | false => rfl
  | true =>
    congr 2
    refine Fintype.sum_equiv (Equiv.addRight ((0,1,0) : Site L)) _ _ fun u => ?_
    change ⟪(σ u).val, (σ (u + (0,1,0))).val⟫_ℝ = _
    simp [sign, add_assoc, show ((0,0,0) : Site L) = 0 from rfl]
    exact real_inner_comm _ _

theorem rows_energy (rev : Bool) (b : ZMod L.val) (σ : Site L → Spin N) :
    torusEnergy (prismMap L.val L.val) σ =
      ∑ j, (bridge id (rows rev b σ j) (rows rev b σ (j+1)) + rung id (rows rev b σ j)) := by
  rw [signed_energy rev, ← (chart rev b).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bridge, rung, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [chart_time, chart_side, chart_last]
  rfl

theorem rows_weight_exp (rev : Bool) (b : ZMod L.val) (β : ℝ) (σ : Site L → Spin N) :
    torusWeight β (prismMap L.val L.val) σ =
      ∏ j, halfKernel β (rows rev b σ j) (rows rev b σ (j+1)) := by
  rw [torusWeight, rows_energy rev b]
  simp only [halfKernel, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_half (fun j => rung id (rows rev b σ j)), add_comm]

theorem grid_weight (rev : Bool) (b : ZMod L.val) (β : ℝ) (x : P → Spin N)
    (w : P → ℝ) (σ : Site L → P) :
    (∏ u, w (σ u)^2) * torusWeight β (prismMap L.val L.val) (x ∘ σ) =
      ∏ j, Q L β x w (rows rev b σ j) (rows rev b σ (j+1)) := by
  rw [rows_weight rev b, rows_weight_exp rev b]
  simp only [Q_eq, combine_weights (fun j => weight w (rows rev b σ j))]
  rfl

theorem total_rows [Fintype P] (rev : Bool) (b : ZMod L.val) (β : ℝ) (x : P → Spin N)
    (w : P → ℝ) (F : (Site L → Spin N) → ℝ) (G : (Fin L.val → Row P L) → ℝ)
    (h : ∀ σ : Site L → P, F (x ∘ σ) = G (rows rev b σ)) :
    total β x w F =
      ∑ z : Fin L.val → Row P L, (∏ j, Q L β x w (z j) (z (j+1))) * G z := by
  refine Fintype.sum_equiv (rowsEquiv P rev b) _ _ fun σ => ?_
  rw [rowsEquiv_apply, h, grid_weight rev b]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
