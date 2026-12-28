module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Ring

/-!
# The prediction error after clipping

The excess event itself is an admissible distant-wall test. Subtracting
its contribution at the clipping level leaves precisely the one-sided
defect of the punctured law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open StatisticalMechanics NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

namespace Trim

open WallGate

variable {t R : ℕ} {C A ε : ℝ} {F H : Observable}

theorem update_wall (hh : IsBoundedObservable H) (he : DependsOn H (cubeWall R : Set Site))
    (σ : SpinConfiguration 2) : gibbsAverage (box (R - 1)) H σ = H σ := by
  simp only [gibbsAverage_finite hh.1, ← integral_patternLaw, wall_fill he, integral_const,
    probReal_univ, one_smul]

theorem residual (hf : IsBoundedObservable F) (hh : IsBoundedObservable H)
    (he : DependsOn H (cubeWall R : Set Site)) :
    prediction (F - H) R =
      ∫ σ, |gibbsAverage (box (R - 1)) F σ - H σ| ∂(freeCube R).toMeasure := by
  rw [prediction_wall (hf.sub hh).1]
  refine integral_congr_ae (Eventually.of_forall fun σ => congrArg abs ?_)
  rw [← update_wall hh he σ]
  exact integral_sub' (hf.integrable _) (hh.integrable _)

theorem clip_step (ht : 0 < t) (hr : 8 * t < R)
    (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : Cost betaChi (box (4 * R) \ box (4 * t)) (box (4 * R) \ box (8 * t))
      (cubeWall (4 * t + 1)) A)
    (hole : HoleBound t R ε)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box t : Set Site)) :
    ∃ Y : Observable, IsBoundedObservable Y ∧ DependsOn Y (box R : Set Site) ∧
      (∀ ω, |Y ω| ≤ C * A * prediction F t) ∧
      prediction (F - Y) R ≤ C * A * ε * prediction F t ∧ PreservesParity F Y ∧
      (IsScalarProbe F → IsScalarProbe Y) := by
  let a := C * A * prediction F t
  let Z := gibbsAverage (box (R - 1)) F
  let H := fun ω => excess a (Z ω)
  let Y := fun ω => clip a (Z ω)
  have ha' : 0 ≤ a := by
    unfold a
    rw [prediction_wall hf.1]
    exact mul_nonneg (mul_pos hC hA).le (integral_nonneg fun _ => abs_nonneg _)
  have hz : IsBoundedObservable Z := hf.gibbsAverage _
  have hl : DependsOn Z (cubeWall R : Set Site) :=
    wall_dependsOn (by omega) hf.1 (hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))
  have hy := bounded_clip ha' hz.1
  have hy' : DependsOn Y (cubeWall R : Set Site) := fun _ _ h => congrArg (clip a) (hl h)
  have scalar (h : IsScalarProbe F) : IsScalarProbe Y :=
    ⟨hy, ⟨R, hy'.mono (Finset.coe_subset.mpr Finset.sdiff_subset)⟩,
      fun O σ τ he => congrArg (clip a) ((h.gibbsAverage _).orthogonal O σ τ he)⟩
  refine ⟨Y, hy, hy'.mono (Finset.coe_subset.mpr Finset.sdiff_subset),
    fun _ => clip_bound ha' _, ?_, parity ha' hf _, scalar⟩
  have hh : IsBoundedObservable H := bounded_excess a hz.1
  have he : DependsOn H (cubeWall R : Set Site) := fun _ _ h => congrArg (excess a) (hl h)
  have hp (ω) : 0 ≤ H ω := by unfold H excess; split <;> norm_num
  have hu (ω) : H ω ≤ 1 := by unfold H excess; split <;> norm_num
  have hv := prediction_outer ht hr hC hA hc ha hf hs hh he
  have hv' : (∫ ω, |Z ω| * H ω ∂(freeCube R).toMeasure) ≤
      a * ∫ ω, H ω ∂(outside t R).toMeasure := by
    simpa only [abs_of_nonneg (hp _)] using hv
  have hz' : IsBoundedObservable (fun ω => |Z ω|) := by
    obtain ⟨M, hM⟩ := hz.2
    exact ⟨continuous_abs.measurable.comp hz.1, M, fun ω => (abs_abs _).le.trans (hM ω)⟩
  rw [residual hf hy hy']
  change (∫ ω, |Z ω - clip a (Z ω)| ∂(freeCube R).toMeasure) ≤ _
  simp only [clip_error ha']
  rw [integral_sub ((hz'.mul hh).integrable _) ((hh.integrable _).const_mul a),
    integral_const_mul]
  apply sub_le_iff_le_add.mpr
  refine hv'.trans ((mul_le_mul_of_nonneg_left (hole H hh.1 he hp hu) ha').trans_eq ?_)
  unfold a
  ring

theorem step (ht : 0 < t) (hr : 8 * t < R)
    (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : Cost betaChi (box (4 * R) \ box (4 * t)) (box (4 * R) \ box (8 * t))
      (cubeWall (4 * t + 1)) A)
    (hole : HoleBound t R ε)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box t : Set Site)) :
    ∃ Y : Observable, IsBoundedObservable Y ∧ DependsOn Y (box R : Set Site) ∧
      (∀ ω, |Y ω| ≤ C * A * prediction F t) ∧
      prediction (F - Y) R ≤ C * A * ε * prediction F t ∧ PreservesParity F Y := by
  obtain ⟨Y, hY, hl, hb, hp, he, _⟩ := clip_step ht hr hC hA hc ha hole hf hs
  exact ⟨Y, hY, hl, hb, hp, he⟩

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
