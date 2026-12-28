module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Matrix
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Chain rule in the moving coefficient ring. The homogeneous
diagonal is taken in the base point. The derivative remains an
operator on all directions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Finset FormalMultilinearSeries Residue
open scoped Topology

variable {ι X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem on_line {f : E → F} {p : FormalMultilinearSeries ℝ E F}
    (h : HasFPowerSeriesAt f p 0) (x : E) :
    Expands (fun t => f (t • x)) (fun i => p i (fun _ => x)) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hu : HasFPowerSeriesAt f p (L 0) := by rwa [map_zero]
  have hv : Expands (f ∘ L) (p.compContinuousLinearMap L).coeff :=
    Restriction.expands_coeff hu.compContinuousLinearMap
  have he : (p.compContinuousLinearMap L).coeff = fun i => p i (fun _ => x) := by
    funext i
    rw [coeff, compContinuousLinearMap_apply]
    apply congrArg
    funext j
    change L 1 = x
    simp [L]
  rw [he] at hv
  exact hv

variable [CompleteSpace E] [CompleteSpace F]

private theorem analytic_chain {f : E → F} {h : X → E} {p : FormalMultilinearSeries ℝ E F}
    {φ : FormalMultilinearSeries ℝ X E} (hp : HasFPowerSeriesAt f p 0)
    (hφ : HasFPowerSeriesAt h φ 0) (h₀ : h 0 = 0) (x : X) (n : ℕ) :
    (p.comp φ).derivSeries n (fun _ => x) =
      ∑ k ∈ range (n+1), ((p.derivSeries.comp φ) k (fun _ => x)).comp
        (φ.derivSeries (n-k) (fun _ => x)) := by
  have hp' : HasFPowerSeriesAt f p (h 0) := by rwa [h₀]
  obtain ⟨r, hr⟩ := hp'
  obtain ⟨s, hs⟩ := hφ
  obtain ⟨t, ht⟩ := hr.hasFPowerSeriesAt.comp hs.hasFPowerSeriesAt
  have h₁ := on_line ht.fderiv.hasFPowerSeriesAt x
  have h₂ := on_line (hr.fderiv.hasFPowerSeriesAt.comp hs.hasFPowerSeriesAt) x
  have h₃ := ((h₂.map (ContinuousLinearMap.compL ℝ X E F)).apply
    (on_line hs.fderiv.hasFPowerSeriesAt x))
  have hu : Tendsto (fun u : ℝ => u • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).smul_const x
  refine congrFun (h₁.unique h₃ ?_) n
  filter_upwards [hu.eventually hs.analyticAt.eventually_analyticAt,
    (hs.analyticAt.continuousAt.tendsto.comp hu).eventually hr.analyticAt.eventually_analyticAt]
    with u h₄ h₅
  exact fderiv_comp _ h₅.differentiableAt h₄.differentiableAt

theorem derivative_chain (p : FormalMultilinearSeries ℝ E F)
    {φ : FormalMultilinearSeries ℝ X E} (h₀ : φ 0 = 0) (x : X) (n : ℕ) :
    (p.comp φ).derivSeries n (fun _ => x) =
      ∑ k ∈ range (n+1), ((p.derivSeries.comp φ) k (fun _ => x)).comp
        (φ.derivSeries (n-k) (fun _ => x)) := by
  have hv : (trim φ (n+1)).sum 0 = 0 := by
    rw [← (trim_series φ (n+1)).coeff_zero (fun _ => 0), trim_eq (Nat.zero_le _), h₀]
    rfl
  have he := analytic_chain (trim_series p (n+1)) (trim_series φ (n+1)) hv x n
  have h := derivative_eq (n := n) (composition_eq
    (fun i hi => trim_eq (p := p) (m := n+1) hi)
    (fun i hi => trim_eq (p := φ) (m := n+1) hi))
  rw [h] at he
  refine he.trans (sum_congr rfl fun k hk => ?_)
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have ha : ((trim p (n+1)).derivSeries.comp (trim φ (n+1))) k =
      (p.derivSeries.comp φ) k :=
    composition_eq (fun i hi => derivative_eq (trim_eq (by omega)))
      (fun i hi => trim_eq (by omega))
  have hb : (trim φ (n+1)).derivSeries (n-k) = φ.derivSeries (n-k) :=
    derivative_eq (trim_eq (by omega))
  rw [ha, hb]

theorem derivative_comp {l : Filter ι} {w : ι → ℝ}
    (p : Family ι E F) {φ : Family ι X E} (h₀ : ∀ s, φ s 0 = 0) :
    Close l w (fun s => ((p s).comp (φ s)).derivSeries)
      ((fun s => (p s).derivSeries.comp (φ s)) ⋄ (fun s => (φ s).derivSeries)) := by
  apply Close.of_diag
  intro s n x
  rw [chain, diag, derivative_chain _ (h₀ s)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
