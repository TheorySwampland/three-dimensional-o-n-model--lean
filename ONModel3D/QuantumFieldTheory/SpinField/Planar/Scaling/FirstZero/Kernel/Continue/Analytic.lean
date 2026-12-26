module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Both the weight and the positions in the pullback are analytic off
the pole. Inversion also preserves distinctness of the insertions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical.Interaction Filter QFTInfra.Foundation
open UniqueCFT (sqLength sqLength_pos)
open UniqueCFT.Kelvin (positions inv_bijective)
open scoped Topology

variable {n : ℕ} {x : Config 2 n} {K : Kernel 2}

private theorem analytic_sqLength (u : Point 2) : AnalyticAt ℝ sqLength u := by
  unfold sqLength dotProduct
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  have h := (ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).analyticAt u
  exact h.mul h

private theorem analytic_weight (δ : ℝ) (hz : Away x) : AnalyticAt ℝ (weight δ) x := by
  unfold weight
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  have hp := sqLength_pos (hz i)
  have ha : AnalyticAt ℝ (fun y : Config 2 n => sqLength (y i)) x :=
    (analytic_sqLength _).comp ((ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2).analyticAt x)
  have hl := (analyticAt_log hp).comp (f := fun y : Config 2 n => sqLength (y i)) ha
  refine (hl.mul (analyticAt_const (v := δ))).rexp.congr ?_
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  change Real.exp (Real.log (sqLength (y i)) * δ) = radius (y i) ^ (2 * δ)
  rw [← Real.rpow_def_of_pos hy,
    ← show radius (y i)^2 = sqLength (y i) from UniqueCFT.radius_sq _]
  simpa only [Nat.cast_ofNat] using
    (Real.rpow_natCast_mul (show 0 ≤ radius (y i) from Real.sqrt_nonneg _) 2 δ).symm

private theorem analytic_positions (hz : Away x) : AnalyticAt ℝ positions x := by
  unfold positions
  refine AnalyticAt.pi fun i => ?_
  have he := (ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2).analyticAt x
  have ha := (analytic_sqLength _).comp he
  unfold UniqueCFT.Kelvin.inv
  simp only [UniqueCFT.radius_sq]
  exact (ha.inv (sqLength_pos (hz i)).ne').smul he

theorem pull_analytic (ha : Analytic K) (δ : ℝ) {n : ℕ} (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (hz : Away x) : AnalyticAt ℝ (pull δ (K n l)) x :=
  (analytic_weight (-δ) hz).mul
    ((ha n l (positions x) (inv_bijective.1.comp hx)).comp (analytic_positions hz))

theorem pull_continuous (ha : Analytic K) (δ : ℝ) {n : ℕ} (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (hz : Away x) : ContinuousAt (pull δ (K n l)) x :=
  (pull_analytic ha δ l hx hz).continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
