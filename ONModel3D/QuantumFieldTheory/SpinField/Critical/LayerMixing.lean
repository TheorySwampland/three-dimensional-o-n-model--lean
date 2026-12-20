module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Direction
import MaximalCorrelation.Covariance

/-! Mixing rules out a nondecaying term of the layer correlation.
Consequently the representing Hausdorff measures have no atom at 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory ProbabilityTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState IsLocalL2 translate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {I : Type} [Fintype I]

theorem spinTwoPoint_tendsto_zero (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) : Tendsto (spinTwoPoint ν) cofinite (𝓝 0) := by
  let k : Fin N := ⟨0,N.pos⟩
  let X (σ : SpinConfiguration N) := (σ 0).val k
  have hc : Continuous X := (EuclideanSpace.proj k).continuous.comp (continuous_spin N 0)
  have hx : IsLocalL2 ν.toMeasure {0} X :=
    ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
      fun _ _ he => congrArg (fun s : Spin N => s.val k) (he 0 rfl)⟩
  have h0 : (∫ σ, X σ ∂ν.toMeasure) = 0 := by
    have he := hs.integral_rotate (LinearIsometryEquiv.neg ℝ) hc
    have hneg (σ) : X (rotate (LinearIsometryEquiv.neg ℝ) σ) = -X σ := rfl
    simp only [hneg,integral_neg] at he
    linarith
  have ht := (hr.mixing _ _ (Set.finite_singleton 0) (Set.finite_singleton 0) X X hx hx
    ).mul_const (N:ℝ)
  rw [zero_mul] at ht
  refine ht.congr fun z => ?_
  rw [covariance_eq_sub hx.memLp (hx.memLp.comp_measurePreserving (hr.stationary z)),h0,
    zero_mul,sub_zero]
  have he := hs.coordinate_pair hr.stationary k 0 z
  rw [sub_zero] at he
  simp only [X,Function.comp_apply,translate,add_zero,Pi.mul_apply,he,div_mul_cancel₀ _
    (by positivity : (N:ℝ) ≠ 0)]

theorem tendsto_layer_site {v : Site} (hv : v ≠ 0) (z : Site) :
    Tendsto (fun n : ℕ => n • v + z) atTop cofinite := by
  have he : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := he
  have hin : Function.Injective (fun n : ℕ => n • v + z) := by
    intro m n h
    have h' := congrFun (add_right_cancel h) i
    simp only [Pi.smul_apply,nsmul_eq_mul] at h'
    exact_mod_cast mul_right_cancel₀ hi h'
  exact hin.tendsto_cofinite.mono_left atTop_le_cofinite

theorem layerCorrelation_tendsto_zero (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) {v : Site} (hv : v ≠ 0) (u : I → Site) (c : I → ℝ) :
    Tendsto (layerCorrelation ν v u c) atTop (𝓝 0) := by
  have ht (i j) := ((spinTwoPoint_tendsto_zero hr hs).comp
    (tendsto_layer_site hv (u i - u j))).const_mul (c i * c j)
  unfold layerCorrelation
  simpa only [Function.comp_def,mul_zero,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => ht i j))

theorem moments_no_atom_one {ρ : FiniteMeasure (Set.Icc (0:ℝ) 1)}
    (ht : Tendsto (fun n : ℕ => ∫ t, (t : ℝ)^n ∂ρ.toMeasure) atTop (𝓝 0)) :
    ρ.toMeasure {t | t.val = 1} = 0 := by
  let A : Set (Set.Icc (0:ℝ) 1) := {t | t.val = 1}
  have hm : MeasurableSet A := measurableSet_eq_fun measurable_subtypeVal measurable_const
  have hl : ρ.toMeasure.real A ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with n
    have hi : Integrable (fun t : Set.Icc (0:ℝ) 1 => t.val^n) ρ.toMeasure :=
      (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hv := integral_mono (μ := ρ.toMeasure)
      ((integrable_const (1:ℝ)).indicator hm) hi (fun t => by
        by_cases h : t ∈ A
        · rw [Set.indicator_of_mem h,show t.val = 1 from h,one_pow]
        · rw [Set.indicator_of_notMem h]
          exact pow_nonneg t.property.1 _)
    simpa only [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] using hv
  exact (measureReal_eq_zero_iff (measure_ne_top ρ.toMeasure A)).mp
    (le_antisymm hl (by positivity))

theorem layer_measure_of_mixing (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) {v : Site} (hv : v ≠ 0) {u : I → Site} {c : I → ℝ}
    (h : HankelPositive (layerCorrelation ν v u c)) :
    ∃ ρ : FiniteMeasure (Set.Icc (0:ℝ) 1),
      (∀ n : ℕ, (∫ t, (t : ℝ)^n ∂ρ.toMeasure) = layerCorrelation ν v u c n) ∧
      ρ.toMeasure {t | t.val = 1} = 0 := by
  obtain ⟨ρ,hρ⟩ := layer_measure h
  refine ⟨ρ,hρ,moments_no_atom_one ?_⟩
  simp only [hρ]
  exact layerCorrelation_tendsto_zero hr hs hv u c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
