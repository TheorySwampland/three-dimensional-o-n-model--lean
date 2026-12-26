module

public import ONModel3D.StatisticalMechanics.Susceptibility.Exit.Edge

/-! With both endpoint radii retained, the first-exit estimate has
coefficient `J/2` and the full exterior two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit

open FixedCenter.Large
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {i j : Fin N} {u v : E → V} {J : E → ℝ} {W : Finset V} {x y : V}

omit [Fintype V] [Fintype E] in
theorem restrict_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (W : Finset V) (e : E) :
    0 ≤ Board.restrict u v J W e := ite_nonneg (hJ e) le_rfl

omit [Fintype E] in
theorem inside_graph (u v : E → V) (i j : Fin N) (hJ : ∀ e, 0 ≤ J e) (W : Finset V)
    (σ : V → Spin N) :
    inside (graph u v i j hJ σ) W = graph u v i j (restrict_nonneg u v hJ W) σ := by
  have hc : (inside (graph u v i j hJ σ) W).coupling =
      Plane.edgeCoupling i j u v (Board.restrict u v J W) σ := by
    funext e
    rw [inside_edge]
    by_cases h : u e ∈ W ∧ v e ∈ W <;> simp [graph, Board.restrict, Plane.edgeCoupling, h]
  unfold inside Prediction.mask graph at *
  congr 1

theorem cut_sharp (hJ : ∀ e, 0 ≤ J e) (hx : x ∈ W) (hy : y ∉ W) (σ : V → Spin N) :
    Board.polar u v i j J x y σ ≤ ∑ e, J e / 2 *
      ((if u e ∈ W ∧ v e ∉ W then
          Board.polar u v i j (Board.restrict u v J W) x (u e) σ * Board.polar u v i j J (v e) y σ
        else 0) +
       (if v e ∈ W ∧ u e ∉ W then
          Board.polar u v i j (Board.restrict u v J W) x (v e) σ * Board.polar u v i j J (u e) y σ
        else 0)) := by
  rw [polar_eq hJ]
  refine (mul_le_mul_of_nonneg_left (edge_bound (graph u v i j hJ σ) W hx hy)
    (mul_nonneg (Plane.radius_nonneg _) (Plane.radius_nonneg _))).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [crossing, inside_graph, polar_eq (restrict_nonneg u v hJ W), polar_eq hJ]
  simp only [graph, Plane.edgeCoupling]
  by_cases hl : u e ∈ W <;> by_cases hr : v e ∈ W <;> simp [hl,hr] <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit
end
