module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Reading
public import ONModel3D.StatisticalMechanics.LeeYang.Taylor
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Tools for the stability of planar sources, continuity/cone-source.md: the reading of
the approximants at a shifted real base point, and entire functions given by integrals
over the spins together with their uniform convergence on discs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter MeasureTheory Metric
open scoped Topology
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (tendsto_shift)

variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {x v : Axis I N → ℝ}
  {P : ℕ → MvPolynomial (Axis I N) ℝ} {W : (I → Spin N) → ℂ} {M : ℝ}

omit [Fintype I] in
theorem mixed_append (l k : List (I × Fin N)) (Q : MvPolynomial (Axis I N) ℝ) :
    mixed l (mixed k Q) = mixed (l ++ k) Q := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [mixed, ih, List.cons_append, mixed]

omit [Fintype I] in
theorem marks_append (l k : List (I × Fin N)) (σ : I → Spin N) :
    marks i (l ++ k) σ = marks i l σ * marks i k σ := by
  induction l with
  | nil => simp [marks]
  | cons p l ih => rw [List.cons_append, marks, ih, marks, mul_assoc]

theorem reads_mixed (h : Reads i x P W M) (k : List (I × Fin N)) :
    Reads i x (fun m => mixed k (P m)) (fun σ => marks i k σ * W σ) M := by
  refine ⟨(continuous_marks i k).mul h.1, h.2.1, fun l => ?_⟩
  simp only [mixed_append, ← mul_assoc, ← marks_append]
  exact h.2.2 (l ++ k)

/-- The approximants read a shifted real base point. -/
theorem reads_shift (h : Reads i x P W M) (hv : v none = 0) :
    Reads i (x + v) P (fun σ => Complex.exp (signal i v σ) * W σ) (M * Real.exp (mass v)) := by
  refine ⟨(continuous_signal i v).cexp.mul h.1, mul_nonneg h.2.1 (Real.exp_pos _).le,
    fun k => ⟨fun m => ?_, ?_⟩⟩
  · have hb := (reads_mixed h k).along_le hv 1 m
    have he : along (fun a => (x a : ℂ)) v 1 = fun a => (((x + v) a : ℝ) : ℂ) := by
      funext a
      simp [along]
    rw [he, complexEval, eval₂_ofReal, norm_one, one_mul] at hb
    exact hb
  · simpa only [mul_left_comm (marks i k _)] using tendsto_shift (reads_mixed h k) hv

/-- Uniform convergence on discs of a jointly continuous family. -/
theorem uniform_zero {G : ℝ → ℂ → ℂ} (h : Continuous fun p : ℝ × ℂ => G p.1 p.2) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (r : ℝ) :
    TendstoUniformlyOn (fun n => G (e n)) (G 0) atTop (closedBall 0 r) := by
  let F : C(ℝ, C(ℂ, ℂ)) := ContinuousMap.curry ⟨fun p : ℝ × ℂ => G p.1 p.2, h⟩
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((F.continuous.tendsto 0).comp he) _ (isCompact_closedBall 0 r)

/-- An exponential integral over the spins is entire. -/
theorem differentiable_integral {V : (I → Spin N) → ℂ} (hV : Continuous V) (hW : Continuous W) :
    Differentiable ℂ fun t : ℂ => ∫ σ, Complex.exp (t * V σ) * W σ ∂prior I N := by
  intro t
  have hc : Continuous fun p : ℂ × (I → Spin N) => V p.2 * Complex.exp (p.1 * V p.2) * W p.2 := by
    fun_prop
  obtain ⟨K, hK⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn
    hc.continuousOn
  have hi (F : (I → Spin N) → ℂ) (hF : Continuous F) : Integrable F (prior I N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := prior I N) (bound := fun _ => K)
    (F := fun t σ => Complex.exp (t * V σ) * W σ)
    (F' := fun t σ => V σ * Complex.exp (t * V σ) * W σ) (x₀ := t) (s := ball t 1)
    (ball_mem_nhds t one_pos) (.of_forall fun s => ?_) (hi _ (by fun_prop)) ?_ ?_
    (integrable_const K) ?_).2.differentiableAt
  · exact (show Continuous fun σ => Complex.exp (s * V σ) * W σ by fun_prop).aestronglyMeasurable
  · exact (show Continuous fun σ => V σ * Complex.exp (t * V σ) * W σ by
      fun_prop).aestronglyMeasurable
  · exact .of_forall fun σ s hs => hK (s, σ) ⟨ball_subset_closedBall hs, Set.mem_univ σ⟩
  · refine .of_forall fun σ s _ => ?_
    have h := (((hasDerivAt_id s).mul_const (V σ)).cexp).mul_const (W σ)
    simpa only [id, one_mul, mul_comm (V σ)] using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
