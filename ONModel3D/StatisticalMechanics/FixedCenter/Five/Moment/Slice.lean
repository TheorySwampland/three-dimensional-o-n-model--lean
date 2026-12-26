module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Product

/-! Freeze every radius except one. The two share coordinates at the
remaining site are linear functions of its squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Set Split MeasureTheory
open scoped unitInterval

variable {V E : Type} {u v : E → V} {J : E → ℝ} {D : ℝ} {d : V → ℝ}

theorem box_mem (hd : Box d) : d ∈ Icc 0 1 := ⟨fun i => (hd.pos i).le, hd.small⟩

theorem share_mem (hd : d ∈ Icc 0 1) (q : V → I) :
    x d q ∈ Icc 0 1 ∧ d - x d q ∈ Icc 0 1 := by
  have hx : 0 ≤ x d q := fun i => mul_nonneg (hd.1 i) (q i).property.1
  have hy : x d q ≤ d := fun i => mul_le_of_le_one_right (hd.1 i) (q i).property.2
  exact ⟨⟨hx, hy.trans hd.2⟩, ⟨sub_nonneg.mpr hy, (sub_le_self _ hx).trans hd.2⟩⟩

variable [DecidableEq V]

theorem box_update (hd : Box d) (i : V) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    Box (Function.update d i z) := by
  refine ⟨fun j => ?_, (Angular.update_mem (box_mem hd) i (Ioc_subset_Icc_self hz)).2⟩
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    exact hz.1
  · rw [Function.update_of_ne hj]
    exact hd.pos j

theorem continuous_line (d : V → ℝ) (i : V) : Continuous (Function.update d i) :=
  continuous_const.update i continuous_id

theorem share_update (d : V → ℝ) (q : V → I) (i : V) (z : ℝ) :
    x (Function.update d i z) q = Function.update (x d q) i (z*(q i).val) ∧
    Function.update d i z - x (Function.update d i z) q =
      Function.update (d-x d q) i (z*(1-(q i).val)) := by
  constructor <;> funext j <;> by_cases hj : j = i
  · subst j
    simp [x]
  · simp [x, Function.update_of_ne hj]
  · subst j
    simp [x, mul_sub]
  · simp [x, Function.update_of_ne hj]

variable [Fintype V] [Fintype E]

theorem imbalance_line_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ)
    (hd : Box d) (i : V) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ imbalance u v J s (Function.update d i z) i := by
  have hc := isClosed_le continuous_const
    ((continuous_imbalance u v J s i).comp (continuous_line d i))
    (f := fun _ => 0)
  rw [← closure_Ioc zero_ne_one] at hz
  exact closure_minimal (fun y hy => imbalance_nonneg u v hJ s (box_update hd i hy) i) hc hz

theorem trunc_update (u v : E → V) (J s : E → ℝ) (w : V → ℝ) (i : V) (K : ℕ) (z t : ℝ) :
    trunc u v J s (Function.update w i (z*t)) i K =
      Slope.low (fun n => Angular.coeff u v J s w i n * t ^ n) K z := by
  rw [trunc, Slope.low_eq, Slope.low_eq, Function.update_self]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Angular.coeff_update, mul_pow, mul_comm (z ^ n), mul_assoc]

theorem continuous_trunc (h : Network u v J D) (s : E → ℝ) (i : V) (K : ℕ) :
    Continuous fun w => trunc u v J s w i K := by
  simp only [trunc, Slope.low_eq]
  exact continuous_finsetSum _ fun n _ =>
    (Angular.continuous_coeff h s i n).mul ((continuous_apply i).pow n)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
