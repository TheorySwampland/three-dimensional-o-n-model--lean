module

public import ONModel3D.StatisticalMechanics.Susceptibility.Leg.Gain

/-! On an induced patch, edges where the height formula need not hold
carry zero coupling. The total angular field is at most the strength
times the number of sites, including boundary sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg

open Finset MeasureTheory PhaseDiagram
open FixedCenter.Large.Plane (radius radius_le_one radius_nonneg coupling charge shifted
  tableWeight tablePartition bracket)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {N : ℕ+} {u v : E → V} {α : E → ℝ} {R : ℕ}
  (P : Board.Patch u v α R) (i j : Fin N) (J : E → ℝ) (h : ℝ) (σ : V → Spin N)

def edge (e : E) : ℝ :=
  Board.restrict u v J P.sites e * (radius i j (σ (u e)) * radius i j (σ (v e)))

def site (x : V) : ℝ := (if x ∈ P.sites then h else 0) * radius i j (σ x)

omit [Fintype V] [Fintype E] in
theorem edge_nonneg {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (e : E) : 0 ≤ edge P i j J σ e :=
  mul_nonneg (ite_nonneg (hJ e) le_rfl) (mul_nonneg (radius_nonneg _) (radius_nonneg _))

omit [Fintype V] [Fintype E] in
theorem site_nonneg {h : ℝ} (hh : 0 ≤ h) (x : V) : 0 ≤ site P i j h σ x :=
  mul_nonneg (ite_nonneg hh le_rfl) (radius_nonneg _)

omit [Fintype E] in
theorem site_sum {h : ℝ} (hh : 0 ≤ h) : ∑ x, site P i j h σ x ≤ h * P.sites.card := by
  calc
    _ ≤ ∑ x, if x ∈ P.sites then h else 0 := sum_le_sum fun x _ =>
      mul_le_of_le_one_right (ite_nonneg hh le_rfl) (radius_le_one _)
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

omit [Fintype V] [Fintype E] in
theorem site_coupling : coupling i j u v (Board.restrict u v J P.sites)
    (fun x => if x ∈ P.sites then h else 0) σ =
      Sum.elim (edge P i j J σ) (site P i j h σ) := rfl

omit [Fintype V] [Fintype E] in
theorem bare_coupling : coupling i j u v (Board.restrict u v J P.sites) 0 σ =
    Sum.elim (edge P i j J σ) 0 := by
  funext q
  cases q with
  | inl => rfl
  | inr => simp [coupling]

theorem read_eq : P.read i j J σ =
    radius i j (σ P.x) * radius i j (σ P.y) *
      (XY.coefficient (charge u v) (Sum.elim (edge P i j J σ) 0) (pair P.x P.y) /
        XY.partition (charge u v) (Sum.elim (edge P i j J σ) 0) 1) := by
  rw [Board.Patch.read, Board.polar, bracket, bare_coupling]
  rfl

theorem patch_gradient (t : ℝ) :
    tablePartition (charge u v) (Sum.elim (edge P i j J σ) (site P i j h σ))
      (Sum.elim (fun e => t * α e) 0) =
    tablePartition (charge u v) (Sum.elim (edge P i j J σ) (site P i j h σ))
      (Sum.elim (gradient u v (fun x => t * P.height x)) 0) := by
  rw [tablePartition, tablePartition]
  refine integral_congr_ae (.of_forall fun z => congrArg Complex.exp ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg (· + _) (sum_congr rfl fun e _ => ?_)
  simp only [Sum.elim_inl, gradient, ← mul_sub]
  by_cases he : u e ∈ P.sites ∧ v e ∈ P.sites
  · rw [P.step e he.1 he.2]
  · simp [edge, Board.restrict, he]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg
end
