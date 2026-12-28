module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Convolution
public import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The Euler operator obeys the formal chain rule on one-parameter
arcs. Truncation takes place before differentiation, and neither formal
series is required to converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Filter Finset FormalMultilinearSeries
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p q : FormalMultilinearSeries ℝ E F} {v u : FormalMultilinearSeries ℝ ℝ E}

theorem expands_coeff {c : ℝ → E} (hc : HasFPowerSeriesAt c v 0) :
    Expands c v.coeff := by
  simpa only [Expands, zero_add] using hasFPowerSeriesAt_iff.mp hc

theorem comp_congr {i : ℕ} (hp : ∀ j ≤ i, p j = q j)
    (hv : ∀ j ≤ i, v j = u j) : (p.comp v).coeff i = (q.comp u).coeff i := by
  simp only [coeff, FormalMultilinearSeries.comp, sum_apply, compAlongComposition_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [hp _ c.length_le]
  apply congrArg
  funext j
  rw [applyComposition, applyComposition, hv _ (c.blocksFun_le j)]

private def cut (p : FormalMultilinearSeries ℝ E F) (n : ℕ) : FormalMultilinearSeries ℝ E F :=
  fun i => if i ≤ n then p i else 0

private theorem cut_eq {i n : ℕ} (hi : i ≤ n) :
    cut p n i = p i := ite_eq_left hi

private theorem cut_series (p : FormalMultilinearSeries ℝ E F) (n : ℕ) :
    HasFPowerSeriesAt (cut p n).sum (cut p n) 0 := by
  have hz (i : ℕ) (hi : n+1 ≤ i) : cut p n i = 0 :=
    ite_eq_right (by omega)
  exact ((cut p n).hasFiniteFPowerSeriesOnBall_of_finite hz).hasFPowerSeriesAt

private theorem cut_deriv {i n : ℕ} (hi : i ≤ n) :
    (cut p (n+1)).derivSeries i = p.derivSeries i := by
  have he : cut p (n+1) (1+i) = p (1+i) := cut_eq (by omega)
  simp only [derivSeries, ContinuousLinearMap.compFormalMultilinearSeries_apply, changeOriginSeries,
    changeOriginSeriesTerm, he]

variable [CompleteSpace E] [CompleteSpace F]

private theorem chain_analytic {f : E → F} {c : ℝ → E}
    (hp : HasFPowerSeriesAt f p 0) (hv : HasFPowerSeriesAt c v 0) (hc : c 0 = 0) :
    euler (p.comp v).coeff = coeffApply (p.derivSeries.comp v).coeff (euler v.coeff) := by
  have hp' : HasFPowerSeriesAt f p (c 0) := hc.symm ▸ hp
  obtain ⟨r, hr⟩ := hp'
  have hd := hr.fderiv.hasFPowerSeriesAt.comp hv
  apply (expands_coeff (hr.hasFPowerSeriesAt.comp hv)).euler_deriv.unique
    ((expands_coeff hd).apply (expands_coeff hv).euler_deriv)
  filter_upwards [hv.analyticAt.continuousAt.tendsto.eventually
    hr.analyticAt.eventually_analyticAt, hv.analyticAt.eventually_analyticAt] with t ht ht'
  rw [fderiv_comp_deriv t ht.differentiableAt ht'.differentiableAt]
  simp only [Function.comp_apply, map_smul]

theorem chain (p : FormalMultilinearSeries ℝ E F) (hv : v 0 = 0) (m : ℕ) :
    euler (p.comp v).coeff m =
      coeffApply (p.derivSeries.comp v).coeff (euler v.coeff) m := by
  have hc : (cut v (m+1)).sum 0 = 0 := by
    rw [← (cut_series v (m+1)).coeff_zero (fun _ => 0), cut_eq (Nat.zero_le _), hv]
    rfl
  have he := congrFun (chain_analytic (cut_series p (m+1)) (cut_series v (m+1)) hc) m
  have h₁ : ((cut p (m+1)).comp (cut v (m+1))).coeff m = (p.comp v).coeff m :=
    comp_congr (fun _ hi => cut_eq (hi.trans (Nat.le_succ m)))
      (fun _ hi => cut_eq (hi.trans (Nat.le_succ m)))
  unfold euler at he ⊢
  rw [h₁] at he
  refine he.trans (sum_congr rfl fun j hj => ?_)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h₂ : ((cut p (m+1)).derivSeries.comp (cut v (m+1))).coeff j =
      (p.derivSeries.comp v).coeff j :=
    comp_congr (fun _ hi => cut_deriv (hi.trans hj'))
      (fun _ hi => cut_eq (hi.trans (hj'.trans (Nat.le_succ m))))
  have h₃ : (cut v (m+1)).coeff (m-j) = v.coeff (m-j) := by
    rw [coeff, coeff, cut_eq (by omega)]
  simp only [h₂, h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
end
