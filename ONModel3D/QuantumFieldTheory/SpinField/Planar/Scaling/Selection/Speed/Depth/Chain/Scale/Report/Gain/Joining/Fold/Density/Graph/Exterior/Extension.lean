module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Array
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A uniform lower estimate gives a continuous factorization in bounded sequences of finite-dimensional vectors. Only the coordinate functionals need Hahn–Banach. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open scoped Classical

variable {X E V U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C γ : ℝ}

theorem factor_scalar (P : U →L[ℝ] V) (f : U →L[ℝ] ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C*‖P x‖) :
    ∃ g : V →L[ℝ] ℝ, ‖g‖ ≤ C ∧ ∀ x, g (P x) = f x := by
  let R := P.toLinearMap
  obtain ⟨j,hj⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  have he (y : LinearMap.range R) : P (j y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hj y)
  have hb (y : LinearMap.range R) : ‖f (j y)‖ ≤ C*‖y‖ := by
    exact (hf (j y)).trans_eq (congrArg (fun v => C*‖v‖) (he y))
  let F := (f.toLinearMap.comp j).mkContinuous C hb
  obtain ⟨g,hg,hg'⟩ := exists_extension_norm_eq (LinearMap.range R) F
  refine ⟨g,hg'.le.trans (ContinuousLinearMap.opNorm_le_bound F hC hb),fun x => ?_⟩
  let y := R.rangeRestrict x
  refine (hg y).trans ?_
  change f (j y) = f x
  have h := hf (j y - x)
  rw [map_sub,map_sub,he,show (y : V) = P x from rfl,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem factor_array [FiniteDimensional ℝ E] (P : U →L[ℝ] V) (B : U →L[ℝ] Both E)
    (hC : 0 ≤ C) (hb : ∀ x n, ‖branch n (B x)‖ ≤ C*‖P x‖) :
    ∃ L : V →L[ℝ] Both E, L.comp P = sync.comp B := by
  let b := (Module.finBasis ℝ E).equivFunL
  let I := Fin (Module.finrank ℝ E)
  let F : ℤ → I → U →L[ℝ] ℝ := fun n i =>
    (ContinuousLinearMap.proj i).comp (b.toContinuousLinearMap.comp ((branch n).comp B))
  let D := ‖b.toContinuousLinearMap‖ * C
  have hd : 0 ≤ D := by unfold D; positivity
  have hf (n : ℤ) (i : I) (x : U) : ‖F n i x‖ ≤ D*‖P x‖ := by
    unfold D
    rw [mul_assoc]
    exact (norm_le_pi_norm (b (branch n (B x))) i).trans
      ((b.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb x n) (norm_nonneg _)))
  choose g hg he using fun n i => factor_scalar P (F n i) hd (hf n i)
  let Q : ℤ → V →L[ℝ] E := fun n =>
    b.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (g n))
  have hq (n : ℤ) : ‖Q n‖ ≤ ‖b.symm.toContinuousLinearMap‖ * D := by
    refine (b.symm.toContinuousLinearMap.opNorm_comp_le _).trans ?_
    refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ hd fun x => ?_)
      (norm_nonneg _)
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg x))).mpr fun i =>
      ((g n i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hg n i) (norm_nonneg _))
  refine ⟨array Q (by positivity) hq,ContinuousLinearMap.ext fun x => ?_⟩
  refine both_ext (array_matched ..) (sync_matched _) fun n => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,array_read,sync_read]
  change b.symm (fun i => g n i (P x)) = branch n (B x)
  rw [show (fun i => g n i (P x)) = b (branch n (B x)) from funext fun i => he n i x]
  exact b.symm_apply_apply _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
