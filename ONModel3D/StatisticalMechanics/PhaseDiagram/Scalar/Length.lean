module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Plus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ErgodicBox
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueMagnetization

/-! For an ergodic law the averages of the two-point function recover the
squared magnetization, as used in continuity/scalar-phase/README.md, §7.2. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory Periodic Quenched
open scoped Topology

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 1)}

private theorem pair_limit (he : IsErgodicGibbsState β ν) :
    Tendsto (fun a => XY.Current.pairAverage (spinTwoPoint ν) (cube a))
      atTop (𝓝 (‖magnetization ν‖^2)) := by
  let W := fun s : Spin 1 => s.val 0
  have hw : Continuous W := by unfold W; fun_prop
  have ht := tendsto_boxMean_of_ergodicGibbs he hw
  let m := magnetization ν 0
  have h0 : (∫ σ, W (σ 0) ∂ν.toMeasure) = m := (magnetization_apply ν 0).symm
  rw [h0] at ht
  have hu := (ht.const_mul 2).const_add (‖magnetization ν‖^2)
  rw [mul_zero, add_zero] at hu
  simp_rw [XY.Current.pairAverage_eq_blockMoment he.2.1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun a => blockMoment_lower he.2.1 _ (cube_nonempty a)) ?_
  intro a
  have hi : Integrable (fun σ => |boxMean a W σ - m|) ν.toMeasure :=
    ((continuous_boxMean a hw).sub (continuous_const (y := m))).abs
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' := ((continuous_blockMean 1 (cube a)).norm.pow 2)
    |>.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  change blockMoment (cube a) ν ≤ ‖magnetization ν‖^2 +
    2 * (∫ σ, |boxMean a W σ - m| ∂ν.toMeasure)
  rw [blockMoment, ← integral_const_mul]
  calc
    _ ≤ ∫ σ, ‖magnetization ν‖^2 + 2 * |boxMean a W σ - m| ∂ν.toMeasure := by
      refine integral_mono hi' ((integrable_const _).add (hi.const_mul _)) fun σ => ?_
      have hproj : (blockMean (cube a) σ) 0 = boxMean a W σ := by
        rw [blockMean, PiLp.smul_apply, smul_eq_mul, boxMean]
        exact congrArg (((cube a).card:ℝ)⁻¹ * ·)
          (map_sum (PiLp.projₗ 2 (fun _ : Fin 1 => ℝ) 0 : SpinSpace 1 →ₗ[ℝ] ℝ)
            (fun x => (σ x).val) (cube a))
      have ha : |boxMean a W σ| ≤ 1 := abs_le.mpr (boxMean_mem_Icc a
        (fun v => abs_le.mp (Ising.abs_coordinate v).le) σ)
      have hm : |m| ≤ 1 := (Ising.norm_coordinate _).symm.trans_le (norm_magnetization_le_one ν)
      simp only [Ising.norm_coordinate, hproj, sq_abs]
      change boxMean a W σ ^ 2 ≤ m ^ 2 + 2 * |boxMean a W σ - m|
      have hs : |boxMean a W σ + m| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      rw [← sub_le_iff_le_add', sq_sub_sq]
      exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    _ = _ := by rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
      probReal_univ, one_smul]

theorem length_of_pair (hb : 0 ≤ β) (he : IsErgodicGibbsState β ν)
    (h : ∀ x : Site, spinTwoPoint ν x = spinTwoPoint (plus β) x) :
    ‖magnetization ν‖ = spontaneousMagnetization 1 β := by
  have ht := pair_limit he
  rw [funext h] at ht
  rw [← plus_length hb, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact tendsto_nhds_unique ht (pair_limit (plus_ergodic hb))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
