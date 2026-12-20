module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.UnitLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Unique
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallRotation

/-! Orthogonal transformations fixing the field coordinate preserve the
long-wave inner product in longitudinal-zero/short.md, lines 15–28.
Degree bounds are transported on the actual single-spin readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {F G : Spin N → ℝ}

theorem DegreeLE.prod_inner {k : ℕ} (v : Fin k → SpinSpace N) :
    DegreeLE k (fun s : Spin N => ∏ i, ⟪v i,s.val⟫_ℝ) := by
  induction k with
  | zero =>
    simp only [Fintype.prod_empty]
    exact DegreeLE.const 1
  | succ k ih =>
    simp only [Fin.prod_univ_succ]
    exact ((ih (fun i => v i.succ)).mul (DegreeLE.inner (v 0))).congr fun _ => mul_comm _ _

theorem DegreeLE.rotate {d : ℕ} (h : DegreeLE d F)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) : DegreeLE d (F ∘ rotateSpin U) := by
  induction h with
  | word hk p =>
    refine ((DegreeLE.prod_inner (fun i => U.symm (EuclideanSpace.single (p i) 1))).mono hk).congr ?_
    intro s
    simp only [Function.comp_apply, U.symm.inner_map_eq_flip,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  | add _ _ ih ig => exact ih.add ig
  | smul _ c ih => exact ih.smul c

theorem maximal_axis_length (hν : Face.IsMaximal β x ν) :
    ‖magnetization ν‖ = spontaneousMagnetization N β := by
  rw [hν.mean, norm_smul, Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]
  simp [EuclideanSpace.single, PiLp.norm_single]

theorem maximal_axis_ergodic (hν : Face.IsMaximal β x ν) (hβ : 0 < β) :
    IsErgodicGibbsState β ν :=
  ergodic_of_pure hν.stationary
    (maximal_phase hβ hν.stationary hν.gibbs (maximal_axis_length hν)).1

theorem axis_stabilizer (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hu : ∀ v, U v x = v x) :
    rotateLaw U ν = ν := by
  have hr : Face.IsMaximal β x (rotateLaw U ν) :=
    ⟨stationary_rotate U hν.stationary, gibbs_rotate U hν.gibbs, by
      rw [magnetization_rotate, hu, hν.coordinate]⟩
  exact (maximal_phase hβ hν.stationary hν.gibbs (maximal_axis_length hν)).2 _
    hr.stationary hr.gibbs (hr.mean.trans hν.mean.symm)

theorem rotateLaw_eq_of_maximal (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val)
    (hβ : 0 < β) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hu : ∀ v, U v x = v x) :
    rotateLaw U ν = ν := by
  refine (hν.unique hN hβ ⟨stationary_rotate U hν.stationary, gibbs_rotate U hν.gibbs, ?_⟩).symm
  rw [magnetization_rotate, hu, hν.coordinate]

open Sparse (fullSample weightedSample tendsto_full_pair unitNewton_pos)

theorem HasWave.inner_stabilizer (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hβ : 0 < β) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hu : ∀ v, U v x = v x) (hF : DegreeLE 4 F) (hG : DegreeLE 4 G) :
    ⟪W (F ∘ rotateSpin U),W (G ∘ rotateSpin U)⟫_ℝ = ⟪W F,W G⟫_ℝ := by
  have hr := rotateConfig_measurePreserving U ν
  rw [axis_stabilizer hν hβ U hu] at hr
  have hm (P : Spin N → ℝ) :
      (∫ σ, (P ∘ rotateSpin U) (σ 0) ∂ν.toMeasure) = ∫ σ, P (σ 0) ∂ν.toMeasure :=
    hr.integral_comp (rotateConfig U).measurableEmbedding (fun σ => P (σ 0))
  have hs (P : Spin N → ℝ) (n : ℕ) (σ : SpinConfiguration N) :
      fullSample ν (P ∘ rotateSpin U) n σ = fullSample ν P n (rotateConfig U σ) := by
    simp only [fullSample, weightedSample, hm]
    rfl
  have he := maximal_axis_ergodic hν hβ
  refine mul_right_cancel₀ unitNewton_pos.ne' (tendsto_nhds_unique_of_eventuallyEq
    (tendsto_full_pair he hβ hw (hF.rotate U) (hG.rotate U))
    (tendsto_full_pair he hβ hw hF hG) (Eventually.of_forall fun n => ?_))
  simp only [hs]
  exact hr.integral_comp (rotateConfig U).measurableEmbedding
    (fun σ => fullSample ν F n σ * fullSample ν G n σ)

theorem HasWave.inner_rotate (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (_hN : 3 ≤ N.val) (hβ : 0 < β) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hu : ∀ v, U v x = v x) (hF : DegreeLE 4 F) (hG : DegreeLE 4 G) :
    ⟪W (F ∘ rotateSpin U),W (G ∘ rotateSpin U)⟫_ℝ = ⟪W F,W G⟫_ℝ :=
  hw.inner_stabilizer hν hβ U hu hF hG

theorem HasWave.zero_rotate (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hu : ∀ v, U v x = v x) (hF : DegreeLE 4 F) (hz : W F = 0) :
    W (F ∘ rotateSpin U) = 0 := by
  have h := hw.inner_rotate hν hN hβ U hu hF hF
  rw [hz, inner_zero_left, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
