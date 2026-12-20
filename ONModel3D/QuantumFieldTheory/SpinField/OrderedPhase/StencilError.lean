module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.StencilMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A deterministic error bound for replacing the sampled Laplacian by
the lattice difference. The error decays even after adding it over the
entire compact window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)
open Infrared

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {μ : FieldLaw N} {R : ℕ → Scale}

theorem exists_stencil_uniform_error (b v : SpinSpace N) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : Scale, 1 ≤ r.val → ∀ σ : SpinConfiguration N,
      |fluctuation v r σ (directionTest b (negativeLaplace f)) -
        couple (laplace (stencilSource r b f hf)) σ| ≤ K * r.val ^ (-(1/2 : ℝ)) := by
  obtain ⟨C,hC,H⟩ := exists_stencil_error_bound f hf
  obtain ⟨D,hD,U⟩ := exists_stencilWindow_bound f hf
  let M := ‖b‖ * (1 + ‖v‖)
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨D*C*M,by positivity,?_⟩
  intro r hr σ
  have hp : 0 < r.val := r.property
  let a := scalarLaplace (compactSample r f hf)
  let d (x : Site) := a x - r.val⁻¹ ^ 2 * negativeLaplace f (samplePoint r x)
  let z (x : Site) := ⟪b,(σ x).val - v⟫_ℝ
  have hb (x : Site) : |d x * z x| ≤ C * r.val⁻¹ ^ 3 * M := by
    rw [abs_mul]
    refine mul_le_mul (H r x) ?_ (abs_nonneg _) (by positivity)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by simp)) (norm_nonneg b))
  have hs : |∑ x ∈ stencilWindow r f hf, d x * z x| ≤ D*C*M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => hb x).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (U r hr) (by positivity)).trans_eq ?_
    field_simp
  rw [abs_sub_comm,stencil_expansion r b v,fluctuation_expansion r b v f hf,← mul_sub,
    ← Finset.sum_sub_distrib,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),mul_comm (D*C*M)]
  simp only [← sub_mul]
  exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp.le _)

theorem tendsto_stencil_second (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) μ)
    (b : SpinSpace N) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun j => ∫ σ, (couple (laplace (stencilSource (R j) b f hf)) σ)^2 ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, (ω (directionTest b (negativeLaplace f)))^2 ∂μ.toMeasure)) := by
  obtain ⟨K,_,hk⟩ := exists_stencil_uniform_error b v f hf
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
    (tendsto_Ioi_atTop.mp hR)).const_mul K
  rw [mul_zero] at ht
  refine tendsto_integral_sq_of_uniform_error
    (fun j => (continuous_eval_const _).comp (continuous_fluctuation v (R j)))
    (fun _ => continuous_couple _) ?_ ht
    (tendsto_fluctuation_sq hl (directionTest b (negativeLaplace f)))
  filter_upwards [(tendsto_Ioi_atTop.mp hR).eventually (eventually_ge_atTop 1)] with j hj
  exact hk (R j) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
