module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction

/-! Exchanging two coordinate axes in the wall projections. The exchange is
an isometry for the critical state, and it sends the projection of the
first bond to the projection of the bond of another direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open OrderedPhase.Wall Stress.Fixed
open Bond (ball P D wall Vector)
open Bond.Single (vector predicted)
open Exterior.Rotation (turn perm)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped InnerProductSpace

variable {ν : Bond.State} (d : Fin 3)

theorem turn_continuous : Continuous (fun σ : SpinConfiguration 2 => σ ∘ turn d) :=
  continuous_pi fun x => continuous_apply (turn d x)

/-- The reading after the exchange of the axes. -/
def turned (F : C(SpinConfiguration 2,ℝ)) : C(SpinConfiguration 2,ℝ) :=
  F.comp ⟨_,turn_continuous d⟩

theorem turned_apply (F : C(SpinConfiguration 2,ℝ)) (σ : SpinConfiguration 2) :
    turned d F σ = F (σ ∘ turn d) := rfl

private theorem sign (i : Fin 3) : (Stress.direction ∘ fun _ : Fin 3 => true) i = 1 ∨
    (Stress.direction ∘ fun _ : Fin 3 => true) i = -1 := by
  simp [Stress.direction]

private theorem ball_stable (r : ℝ) : Stable (turn d) (ball r) := by
  intro x
  rw [Bond.mem_ball,Bond.mem_ball]
  have he : ‖NonGaussian.Height.point (turn d x)‖ = ‖NonGaussian.Height.point x‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    have hi (i : Fin 3) : ‖NonGaussian.Height.point (turn d x) i‖ ^ 2 =
        ‖NonGaussian.Height.point x (perm d i)‖ ^ 2 := by
      simp [NonGaussian.Height.point,turn,signedPermutation,Stress.direction]
    simp only [hi]
    exact Equiv.sum_comp (perm d) fun i => ‖NonGaussian.Height.point x i‖ ^ 2
  rw [he]

theorem resample_turned (r : ℝ) (F : C(SpinConfiguration 2,ℝ)) (σ : SpinConfiguration 2) :
    resample betaChi (ball r) (turned d F) σ = resample betaChi (ball r) F (σ ∘ turn d) := by
  have hb : MapsBonds (turn d) := signedPermutation_mapsBonds (perm d) _ sign
  have hi : Function.Bijective (turn d) := signedPermutation_bijective (perm d) _ sign
  exact update_expectation_comp hb hi (ball_stable d r) F σ

theorem integral_turned (hν : IsFreeBoundaryState betaChi ν) (F : C(SpinConfiguration 2,ℝ)) :
    ∫ σ, turned d F σ ∂ν.toMeasure = ∫ σ, F σ ∂ν.toMeasure :=
  integral_signedPermutation (Threshold.reflected hν).1.cubic (perm d) (fun _ => true)
    F.continuous.measurable

theorem inner_turned (hν : IsFreeBoundaryState betaChi ν) (F G : C(SpinConfiguration 2,ℝ)) :
    ⟪vector ν (turned d F),vector ν (turned d G)⟫_ℝ = ⟪vector ν F,vector ν G⟫_ℝ := by
  simp only [vector,ContinuousMap.inner_toLp,starRingEnd_apply,star_trivial]
  exact integral_turned d hν (G * F)

/-- The wall projection of the bond of direction d at the origin. -/
def axis (ν : Bond.State) (r : ℝ) : Vector ν := vector ν (turned d (wall ν r 0))

theorem axis_zero (r : ℝ) : axis 0 ν r = P ν r 0 := by
  have he : turned 0 (wall ν r 0) = wall ν r 0 := by
    ext σ
    rw [turned_apply]
    congr 1
    funext x
    change σ (turn 0 x) = σ x
    congr 1
    funext i
    simp [turn,signedPermutation,perm,Stress.direction]
  rw [axis,he]
  rfl

theorem predicted_turned (r : ℝ) (F : C(SpinConfiguration 2,ℝ)) :
    predicted ν r (turned d F) =
      vector ν (turned d ⟨_,continuous_resample betaChi (ball r) F⟩) := by
  unfold predicted
  congr 1
  ext σ
  exact resample_turned d r F σ

theorem inner_axis (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) (F : C(SpinConfiguration 2,ℝ)) :
    ⟪axis d ν r,predicted ν r (turned d F)⟫_ℝ = ⟪P ν r 0,predicted ν r F⟫_ℝ := by
  rw [axis,predicted_turned,inner_turned d hν]
  rfl

theorem axis_mean (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) (c : ℝ) :
    ⟪axis d ν r,predicted ν r (ContinuousMap.const _ c)⟫_ℝ = 0 := by
  have he : ContinuousMap.const (SpinConfiguration 2) c = turned d (ContinuousMap.const _ c) := rfl
  rw [he,inner_axis d hν]
  have hc : predicted ν r (ContinuousMap.const (SpinConfiguration 2) c) =
      vector ν (ContinuousMap.const _ c) := by
    unfold predicted
    congr 1
    ext σ
    change resample betaChi (ball r) (ContinuousMap.const _ c) σ = c
    rw [← integral_updateLaw]
    simp only [ContinuousMap.const_apply,integral_const,probReal_univ,one_smul]
  rw [hc]
  have h := Bond.exterior_pair hν (ball r) (Unit.U ν 0) (ContinuousMap.const _ c) (fun _ _ => rfl)
  have hz : ∫ σ, Unit.U ν 0 σ * (ContinuousMap.const (SpinConfiguration 2) c) σ ∂ν.toMeasure = 0 := by
    simp only [ContinuousMap.const_apply,integral_mul_const]
    have hu : ∫ σ, Unit.U ν 0 σ ∂ν.toMeasure = 0 := by
      change ∫ σ, (bondValue 2 (0,0) σ - readings ν (bondValue 2 (0,0))) ∂ν.toMeasure = 0
      rw [integral_sub ((bondValue 2 (0,0)).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const _),integral_const,probReal_univ,one_smul]
      exact sub_self _
    rw [hu,zero_mul]
  rw [hz] at h
  change ⟪ContinuousMap.toLp 2 ν.toMeasure ℝ (wall ν r 0),
    ContinuousMap.toLp 2 ν.toMeasure ℝ (ContinuousMap.const _ c)⟫_ℝ = 0
  rw [ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,Bond.wall_origin]
  rw [h]
  exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)

theorem norm_axis (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) : ‖axis d ν r‖ = D ν r := by
  have h := inner_turned d hν (wall ν r 0) (wall ν r 0)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis
