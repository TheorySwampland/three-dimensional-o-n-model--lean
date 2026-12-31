module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Action

/-! Operator-norm convergence for the moving linearization in the
finite arc algebra, and stability of the limiting linearization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open Filter Finset MvPowerSeries
open ContinuousLinearMap (single proj)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open scoped Topology Classical

variable {n M : ℕ} {X Y E ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_action :
    Continuous (apply (n := n) (X := X) (Y := Y)) := by
  have he : apply (n := n) (X := X) (Y := Y) =
      fun A => ∑ k, (single ℝ (fun _ : Index n => Y) k).comp
        (∑ i, ∑ j, component k (basis n i * basis n j) • (A i).comp (proj j)) := by
    funext A
    refine ContinuousLinearMap.ext fun v => ?_
    rw [_root_.sum_apply]
    exact (univ_sum_single (apply A v)).symm
  rw [he]
  refine continuous_finsetSum _ fun k _ => continuous_const.clm_comp
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  have ht : Continuous (fun A : Values n (X →L[ℝ] Y) => (A i).comp
      (proj j : Values n X →L[ℝ] X)) :=
    (continuous_apply i).clm_comp continuous_const
  exact (continuous_const (y := component k (basis n i * basis n j))).smul ht

variable [CompleteSpace E] [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {f : (ι → ℝ) × E → E} {x : ℕ → (ι → ℝ) → E} {a : (ι → ℝ) → E}

omit [DecidableEq ι] in
theorem fiber_analytic {p : (ι → ℝ) × E} (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fiber f) p := by
  let L := (ContinuousLinearMap.compL ℝ E ((ι → ℝ) × E) E).flip
    (ContinuousLinearMap.inr ℝ (ι → ℝ) E)
  exact (L.analyticAt _).comp hf.fderiv

theorem Orbit.linear_limit (h : Orbit f x a) :
    Tendsto (fun k => apply (expand hn ψ (series (x k) (fiber f)))) atTop
      (𝓝 (apply (expand hn ψ (series a (fiber f))))) :=
  (continuous_action.tendsto _).comp (h.observe hn ψ
    (fun k => fiber_analytic (h.step k)) (fiber_analytic h.near))

theorem Orbit.linear_stable (h : Orbit f x a) (hz : ∀ i, constantCoeff (F i) = 0) :
    Summable fun k : ℕ => ‖apply (expand hn ψ (series a (fiber f))) ^ k‖ :=
  Power.sampled hz hn ψ (series_analytic h.branch (fiber_analytic h.near)) h.stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
