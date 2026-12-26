module

public import ONModel3D.StatisticalMechanics.Susceptibility.Exit.Restriction

/-! The conditional first-exit inequality used to find a patch. The
stronger `cut_sharp` retains the second correlation and the factor one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {i j : Fin N} {u v : E → V} {J : E → ℝ} {W : Finset V} {x y : V}

/-- Stop the conditional XY path when it first leaves the chosen sites. -/
theorem cut (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (_off : ∀ e, u e ≠ v e)
    (hx : x ∈ W) (hy : y ∉ W) (σ : V → Spin N) :
    Board.polar u v i j J x y σ ≤ ∑ e, J e *
      ((if u e ∈ W ∧ v e ∉ W then Board.polar u v i j (Board.restrict u v J W) x (u e) σ else 0) +
       (if v e ∈ W ∧ u e ∉ W then Board.polar u v i j (Board.restrict u v J W) x (v e) σ else 0)) := by
  have h (a b : V) :
      (if a ∈ W ∧ b ∉ W then
        Board.polar u v i j (Board.restrict u v J W) x a σ * Board.polar u v i j J b y σ else 0) ≤
      (if a ∈ W ∧ b ∉ W then Board.polar u v i j (Board.restrict u v J W) x a σ else 0) := by
    split
    · exact mul_le_of_le_one_right (nonneg hij (restrict_nonneg u v hJ W) x a σ)
        (le_one hij hJ b y σ)
    exact le_rfl
  have hp (a b : V) :
      0 ≤ (if a ∈ W ∧ b ∉ W then
        Board.polar u v i j (Board.restrict u v J W) x a σ * Board.polar u v i j J b y σ else 0) :=
    ite_nonneg (mul_nonneg (nonneg hij (restrict_nonneg u v hJ W) x a σ) (nonneg hij hJ b y σ))
      le_rfl
  refine (cut_sharp hJ hx hy σ).trans (Finset.sum_le_sum fun e _ => ?_)
  exact mul_le_mul (half_le_self (hJ e)) (add_le_add (h _ _) (h _ _))
    (add_nonneg (hp _ _) (hp _ _)) (hJ e)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit
end
