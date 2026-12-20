module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PolynomialWave
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockSite
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SmoothResponse

/-! Orthogonality of the polynomial waves implies independence for the
smooth tests in longitudinal-zero/sparse.md, lines 10–16 and 83–87. All
readings are pulled back to the original configuration space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField
open Critical (RealTest)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W W' : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {P Q : Spin N → ℝ}

theorem HasWave.inner_eq (h : HasWave (encode N) ν W) (h' : HasWave (encode N) ν W')
    (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P) :
    ⟪W Q,W P⟫_ℝ = ⟪W' Q,W' P⟫_ℝ := by
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  have he := tendsto_nhds_unique (h.pair hQ hP (negativeLaplace f) (negativeLaplace f))
    (h'.pair hQ hP _ _)
  rw [newtonPair,integral_negativeLaplace_newton_energy f hf] at he
  exact mul_right_cancel₀ hp.ne' he

theorem continuous_scalarSample (ν : ProbabilityMeasure (SpinConfiguration N)) (hP : DegreeLE 4 P)
    (r : Scale) (f : RealTest) : Continuous (scalarSample ν P r f) := by
  obtain ⟨p,rfl⟩ := hP.mem_range le_rfl
  simp_rw [show scalarSample ν (affineReading (encode N) p) r f =
    fun σ => polynomialField (encode N) ν r σ (directionTest p.2 f) from
      funext (scalarSample_affineReading (continuous_encode N) ν p r f)]
  exact (continuous_eval_const _).comp (continuous_polynomialField (continuous_encode N) ν r)

namespace Sparse

theorem tendsto_smooth_reading (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hw : HasWave (encode N) ν W) (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P)
    (ho : ⟪W Q,W P⟫_ℝ = 0) {I : Type} [Fintype I]
    (f : RealTest) (g : I → RealTest) {H : EuclideanSpace ℝ I → ℝ}
    (hH : Continuous H) (hH₁ : ∀ y, |H y| ≤ 1) :
    Tendsto (fun n => ∫ σ, scalarSample ν Q (dyadicScale n) f σ *
      H (WithLp.toLp 2 (fun i => scalarSample ν P (dyadicScale n) (g i) σ)) ∂ν.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨W',A,ρ,hw',hA,hc,hρ,hl⟩ := exists_polynomial_wave_of_two_le hN hβ he
  have hz := (hw'.inner_eq hw hQ hP).trans ho
  obtain ⟨q,rfl⟩ := hQ.mem_range le_rfl
  obtain ⟨p,rfl⟩ := hP.mem_range le_rfl
  rw [hA] at hz
  have hsub : HasFieldLimit atTop (fun n => (imageLaw (encode N) ν).map
      (fluctuation (magnetization (imageLaw (encode N) ν)) (dyadicScale n))) ρ := by
    simp_rw [← map_polynomialField (continuous_encode N)]
    exact ⟨hl.1.comp tendsto_dyadicScale,fun m u =>
      ⟨(hl.2 m u).1,fun n => (hl.2 m u).2.1 (dyadicScale n),
        (hl.2 m u).2.2.comp tendsto_dyadicScale⟩⟩
  have hpair (i : I) : vectorPair A (directionTest q.2 f) (directionTest p.2 (g i)) = 0 := by
    rw [← hρ.pair,hc.limit tendsto_dyadicScale hsub]
    exact mul_eq_zero_of_left hz _
  have hm (r : Scale) := (continuous_polynomialField (continuous_encode N) ν r).measurable
  have ht := tendsto_eval_mul_test hm hl hρ (directionTest q.2 f)
    (fun i => directionTest p.2 (g i)) hpair hH hH₁
  simp_rw [scalarSample_affineReading (continuous_encode N)]
  exact ht.comp tendsto_dyadicScale

end Sparse

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
