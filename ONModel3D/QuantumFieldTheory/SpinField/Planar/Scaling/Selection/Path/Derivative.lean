module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Differentiation commutes with truncation of the moving coefficient
series after lowering the cutoff by one. The full series need not converge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Finset FormalMultilinearSeries

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem derivative_partialSum (p : FormalMultilinearSeries ℝ E T) (k : ℕ) (x : E) :
    HasFDerivAt (p.partialSum (k+1)) (p.derivSeries.partialSum k x) x := by
  let q : FormalMultilinearSeries ℝ E T := fun n => if n < k+1 then p n else 0
  have hq (n : ℕ) (hn : k+1 ≤ n) : q n = 0 := ite_eq_right (not_lt.mpr hn)
  have he : q.sum = p.partialSum (k+1) := by
    funext y
    rw [q.sum_of_finite hq]
    exact sum_congr rfl fun n hn => by rw [show q n = p n from ite_eq_left (mem_range.mp hn)]
  have h := q.hasFiniteFPowerSeriesOnBall_of_finite hq
  rw [he] at h
  have hx : x ∈ Metric.eball (0 : E) ⊤ := by simp
  have hd := (h.cpolynomialAt_of_mem hx).analyticAt.differentiableAt.hasFDerivAt
  rw [h.fderiv.eq_partialSum' x hx k le_rfl, sub_zero] at hd
  have he' : q.derivSeries.partialSum k x = p.derivSeries.partialSum k x := by
    apply sum_congr rfl
    intro n hn
    have hn₀ := mem_range.mp hn
    have hn' : q (1+n) = p (1+n) := ite_eq_left (by omega)
    simp only [derivSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply,
      changeOriginSeries, changeOriginSeriesTerm, hn']
  exact he' ▸ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
