module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Sum

/-! Restrict the action derivative to tangent directions without losing summability of the powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries Finset Filter
open Iterate (fiber series)
open scoped Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P G : E →L[ℝ] E}

theorem restrict_decay (h : P * G = G) (hd : Summable fun k : ℕ => ‖G^k‖) :
    Summable fun k : ℕ => ‖(G * P)^k‖ := by
  have he (k : ℕ) : (G * P)^(k+1) = G^(k+1) * P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,ih,pow_succ G (k+1),← mul_assoc, mul_assoc (G^(k+1)),h]
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => ?_) (((summable_nat_add_iff 1).mpr hd).mul_right ‖P‖)
  rw [he]
  exact norm_mul_le _ _

variable {f : E → E} {x y : E}

theorem stable_derivative (hf : HasFDerivAt f G x)
    (h : ∀ z, P (f z) = f z - y) : P * G = G := by
  have he := P.hasFDerivAt.comp x hf
  rw [show P ∘ f = fun z => f z - y from funext h] at he
  exact he.unique (hf.sub_const y)

variable [CompleteSpace E] [Fintype ι] [DecidableEq ι]
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {U : (ι → ℝ) → E} {A : (ι → ℝ) × E → E}

theorem stable_linear (hu : AnalyticAt ℝ U 0) (ha : AnalyticAt ℝ A (0,U 0))
    (h : ∀ z w, P (A (z,w)) = A (z,w) - y) :
    Power.diagonal n P * apply (expand hn ψ (series U (fiber A))) =
      apply (expand hn ψ (series U (fiber A))) := by
  let L := ContinuousLinearMap.compL ℝ E E E P
  have he : L ∘ series U (fiber A) =ᶠ[𝓝 0] series U (fiber A) := by
    have ht : Tendsto (fun z => (z,U z)) (𝓝 0) (𝓝 (0,U 0)) :=
      tendsto_id.prodMk_nhds hu.continuousAt.tendsto
    filter_upwards [ht.eventually ha.eventually_analyticAt] with z hz
    exact stable_derivative (Iterate.fiber_deriv hz) (h z)
  have hr := Iterate.series_analytic hu (Iterate.fiber_analytic ha)
  have hm := expand_congr hn ψ hr he.symm
  rw [expand_map hn ψ hr L] at hm
  have hp (i : Index n) (x : E) :
      P (expand hn ψ (series U (fiber A)) i x) = expand hn ψ (series U (fiber A)) i x :=
    DFunLike.congr_fun (congrFun hm.symm i) x
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  change P (apply (expand hn ψ (series U (fiber A))) v i) = _
  simp only [apply_at,map_sum,map_smul,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
