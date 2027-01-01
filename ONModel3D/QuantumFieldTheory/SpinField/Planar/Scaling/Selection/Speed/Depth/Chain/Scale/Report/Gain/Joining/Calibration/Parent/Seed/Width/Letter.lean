module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Repriced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Limit

/-! Lower the same stationary letters to the activity width. The ordered
projection and unordered covariance survive on the actual repriced measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Network Network.Flow
open Slot (Mass Local)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice reprice_norm reprice_tested reprice_point reprice_vacuum)
open Recovery.Letter.Restart.Symmetry (Group3)
open Symmetry
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u : ℝ} {η θ : Wide} (hw : η.val ≤ θ.val)
    {ρ : Group3 →* Equiv.Perm A} {U : A → Mass F u}

local notation "R" => reprice (F := F) (le_refl u) hw

theorem same {x y : Mass F u} (h : Turn.Same θ x y) :
    Turn.Same η (R x) (R y) := by
  intro L ht hp
  have hf : Initial.Tested (L.comp R) := by
    obtain ⟨f,hf⟩ := ht
    obtain ⟨t,he⟩ := reprice_tested (F := F) (le_refl u) hw f
    exact ⟨t,fun a => (hf _).trans (he a)⟩
  refine h (L.comp R) hf ?_
  intro a b he
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    reprice_point,reprice_point]
  exact hp a b he

theorem strong (h : Spatial.Strong ρ θ U) : Spatial.Strong ρ η (R ∘ U) := by
  intro g a
  simp only [Function.comp_apply,Cube.action,Experiment.Price.pushed_reprice]
  exact same hw (h g a)

theorem projected (h : Initial.Orbit.project ρ U = U) :
    Initial.Orbit.project ρ (R ∘ U) = R ∘ U := by
  funext a
  have he := congrArg R (congrFun h a)
  simp only [Initial.Orbit.project_apply,Pi.smul_apply,Finset.sum_apply,
    map_smul,map_sum,Initial.Orbit.action_apply,← Cube.internal,
    Function.comp_apply,Experiment.Price.pushed_reprice] at he ⊢
  exact he

variable [Fintype A]

theorem total (h : ∑ a, U a = Report.vacuum F u θ) :
    ∑ a, (R ∘ U) a = Report.vacuum F u η := by
  simp only [Function.comp_apply,← map_sum,h,reprice_vacuum]

theorem bound : ‖R ∘ U‖ ≤ ‖U‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr fun a => ?_
  exact ((R).le_of_opNorm_le_of_le (reprice_norm _ _) (norm_le_pi_norm U a)).trans_eq (one_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
