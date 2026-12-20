module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMean
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PolynomialWave
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AxialRotation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.VectorLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude

/-! From the vanishing axial wave in longitudinal-zero/short.md, line 85,
to the longitudinal test along every real scale of continuity/ergodic.md.
The rotation back to the specified direction holds at each individual scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

namespace Longitudinal

open PolynomialField
open Critical (RealTest)

variable {N : ℕ+} {x : Fin N} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {e : Spin N}

def axisSpin (x : Fin N) : Spin N :=
  ⟨Length.pole x, mem_sphere_zero_iff_norm.mpr (Length.norm_pole x)⟩

theorem scalarSample_axisValue (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Fin N)
    (r : Scale) (f : RealTest) (σ : SpinConfiguration N) :
    scalarSample ν (axisValue x) r f σ =
      fluctuation (magnetization ν) r σ (directionTest (axisSpin x).val f) := by
  rw [← ((isFluctuation _ r).2 σ (directionTest (axisSpin x).val f)).tsum_eq]
  unfold scalarSample
  apply tsum_congr
  intro a
  rw [directionTest_apply, real_inner_smul_left, inner_sub_right]
  simp only [axisSpin, Length.inner_pole, ← axisMean_axisValue ν x]
  rfl

theorem longitudinalZero_of_axis_zero (hw : HasWave (encode N) ν W)
    (hz : W (axisValue x) = 0) : LongitudinalZero ν (axisSpin x) := by
  have ht := hw.energy ((degree_axisValue x).mono (by decide))
    Critical.plateau Critical.plateauBump.hasCompactSupport
  simpa only [LongitudinalZero, scalarSample_axisValue, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul] using ht

theorem longitudinalZero_of_maximal_axis (hN : 5 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) (hm : 0 < m) (hmag : magnetization ν = m • e.val)
    (hz : ∀ (x : Fin N) (μ : ProbabilityMeasure (SpinConfiguration N))
      (W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)), Face.IsMaximal β x μ →
      0 < spontaneousMagnetization N β → HasWave (encode N) μ W → W (axisValue x) = 0) :
    LongitudinalZero ν e := by
  have h4 : 4 ≤ N.val := by omega
  have hlen : m = spontaneousMagnetization N β := by
    simpa only [hmag, norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg hm.le, mul_one]
      using ergodic_length_of_four_le h4 hβ he
  let i : Fin N := ⟨0, N.property⟩
  let U := (ℝ ∙ (e.val - (axisSpin i).val))ᗮ.reflection
  have hu : U e.val = (axisSpin i).val := Submodule.reflection_sub
    ((norm_eq_of_mem_sphere e).trans (norm_eq_of_mem_sphere (axisSpin i)).symm)
  have hμ : Face.IsMaximal β i (rotateLaw U ν) := by
    refine .of_mean (stationary_rotate U he.2.1) (gibbs_rotate U he.1) ?_
    rw [magnetization_rotate, hmag, U.map_smul, hu, hlen]
    rfl
  have he' := ergodic_of_pure hμ.stationary (hμ.pure (by omega) hβ)
  obtain ⟨V, _, _, hV, _⟩ := exists_polynomial_wave h4 hβ he'
  have ht := longitudinalZero_of_axis_zero hV (hz i _ V hμ (hm.trans_eq hlen) hV)
  unfold LongitudinalZero at ht ⊢
  refine ht.congr fun r => ?_
  simpa only [hu] using integral_direction_rotate_at_scale ν U r e.val
    (negativeLaplace Critical.plateau)

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
