module

public import UniqueCFT.Analysis.Normal.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.AtTopBot.Finset

/-! A bounded weakly holomorphic Hilbert-space function is strongly
holomorphic, by finite-dimensional orthogonal projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem analytic_of_inner {f : ℂ → H} {D : Set ℂ} (ho : IsOpen D) {M : ℝ}
    (hb : ∀ z ∈ D, ‖f z‖ ≤ M)
    (h : ∀ x : H, DifferentiableOn ℂ (fun z => ⟪x, f z⟫_ℂ) D) :
    AnalyticOnNhd ℂ f D := by
  classical
  let U (s : Finset H) := Submodule.span ℂ (s : Set H)
  let F (s : Finset H) (z : ℂ) := (U s).starProjection (f z)
  refine UniqueCFT.NormalFamily.analytic_limit (M := M) (l := atTop) (Q := F) ho ?_ ?_ ?_
  · intro s
    apply DifferentiableOn.analyticOnNhd _ ho
    let b := stdOrthonormalBasis ℂ (U s)
    have he (z : ℂ) : F s z = ∑ i, ⟪(b i : H), f z⟫_ℂ • (b i : H) := by
      simp only [F, b.starProjection_eq_sum_rankOne, sum_apply,
        InnerProductSpace.rankOne_apply]
    rw [funext he]
    exact DifferentiableOn.fun_sum fun i _ => (h (b i)).smul_const (b i : H)
  · intro s z hz
    exact ((U s).norm_starProjection_apply_le (f z)).trans (hb z hz)
  · intro z _
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop (f z)] with s hs
    exact ((U s).starProjection_eq_self_iff.mpr (Submodule.subset_span hs)).symm

theorem differentiable_of_inner {f : ℂ → H} {D : Set ℂ} (ho : IsOpen D) {M : ℝ}
    (hb : ∀ z ∈ D, ‖f z‖ ≤ M)
    (h : ∀ x : H, DifferentiableOn ℂ (fun z => ⟪x, f z⟫_ℂ) D) :
    DifferentiableOn ℂ f D :=
  (analytic_of_inner ho hb h).differentiableOn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
