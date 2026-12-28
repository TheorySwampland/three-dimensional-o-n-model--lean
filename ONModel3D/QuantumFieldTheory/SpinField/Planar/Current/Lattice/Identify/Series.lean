module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Truncation of an analytic series on a grid

A partial sum is a polynomial on every line and is killed by enough
forward differences. The remainder is exponentially small on a ball.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Grid

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line_term (P : FormalMultilinearSeries ℝ E ℝ) (k : ℕ) (x h : E) (t : ℝ) :
    P k (fun _ => x + t • h) =
      ∑ s : Finset (Fin k), t ^ s.card • P k (s.piecewise (fun _ => h) (fun _ => x)) := by
  rw [add_comm x]
  change P k ((fun _ => t • h) + fun _ => x) = _
  rw [(P k).map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  let v := s.piecewise (fun _ => h) (fun _ => x)
  have he : s.piecewise (fun i => t • v i) v = s.piecewise (fun _ => t • h) (fun _ => x) := by
    funext i
    by_cases hi : i ∈ s <;> simp [v, Finset.piecewise, hi]
  simpa only [he, Finset.prod_const] using (P k).map_piecewise_smul (fun _ => t) v s

/-- The term of arity k has degree at most k on every affine line,
so an n-fold difference kills the entire partial sum through k < n. -/
theorem partialSum_diff_zero (P : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) (x h : E) :
    (fwdDiff h)^[n] (P.partialSum n) x = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [FormalMultilinearSeries.partialSum, ← Nat.cast_smul_eq_nsmul ℝ,
    line_term, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hs : s.card < n :=
    (s.card_le_univ.trans_eq (Fintype.card_fin k)).trans_lt (Finset.mem_range.mp hk)
  have hz := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hs) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at hz
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at hz
  simp only [← smul_assoc, ← Finset.sum_smul, hz, zero_smul]

/-- A single closed ball gives the same geometric decay rate for
every truncation order, including zero. -/
theorem analytic_tail
    {K : E → ℝ} {p : E} (hk : AnalyticAt ℝ K p) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∃ P : FormalMultilinearSeries ℝ E ℝ,
      ∀ (n : ℕ) (z : E), ‖z‖ ≤ r → ‖K (p + z) - P.partialSum n z‖ ≤ C * (1 / 256 : ℝ) ^ n := by
  obtain ⟨P,R,hP⟩ := hk
  obtain ⟨s,hs,hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hs)
  obtain ⟨a,ha,C,hC,hbound⟩ := hP.uniform_geometric_approx' hsR
  have hq : (0 : ℝ) < 1 / 256 := by norm_num
  refine ⟨C,hC,_,mul_pos hq hs',P,?_⟩
  intro n z hz
  have hin : z ∈ Metric.ball (0 : E) s := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt (mul_lt_of_lt_one_left hs' (by norm_num))
  have hn := div_nonneg (norm_nonneg z) hs'.le
  have hle : a * (‖z‖ / s) ≤ 1 / 256 :=
    (mul_le_of_le_one_left hn ha.2.le).trans ((div_le_iff₀ hs').mpr hz)
  exact (hbound z hin n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.1.le hn) hle n) hC.le)

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Grid
