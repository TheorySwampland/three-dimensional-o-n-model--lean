module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Field.GeomSum

/-! The geometric tail of the path estimate and its exponential decay,
ising-ii/random.md, lines 110–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

theorem geometric_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (m d : ℕ) :
    (∑ n ∈ Finset.range m, if d ≤ n then q^n else 0) ≤ q^d / (1-q) := by
  have he : (Finset.range m).filter (fun n => d ≤ n) = Finset.Ico d m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [← Finset.sum_filter, he]
  exact geom_sum_Ico_le_of_lt_one hq hq1

theorem exists_exp_geometric {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, q^d ≤ Real.exp (-c*d) := by
  refine ⟨1-q, sub_pos.mpr hq1, fun d => ?_⟩
  rw [neg_sub, mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hq (by simpa only [sub_add_cancel] using Real.add_one_le_exp (q-1)) d

end QFTModel.ONModel3D.StatisticalMechanics.Directional
