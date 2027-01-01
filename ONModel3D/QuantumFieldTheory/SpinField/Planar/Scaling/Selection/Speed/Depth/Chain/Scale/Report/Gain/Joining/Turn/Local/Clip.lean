module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Read

/-! Project the singleton and multisite coordinates onto a finite region with norm at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Network Network.Flow Acceleration Acceleration.Bundle
open scoped Classical ENNReal
variable {ι : Type} {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

def keep (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ι → Prop) : Section E →L[ℝ] Section E :=
  linear (fun i => if p i then get E i else 0) zero_le_one fun i => by
    split
    · exact get_norm i
    rw [norm_zero]
    exact zero_le_one

theorem keep_norm (p : ι → Prop) : ‖keep E p‖ ≤ 1 :=
  norm_linear _ _ _

theorem keep_apply (p : ι → Prop) (x : Section E) (i : ι) :
    keep E p x i = if p i then x i else 0 := by
  rw [keep,linear_apply]
  split <;> rfl

variable {κ : Type} {F : Frame κ} {u r : ℝ}

def clip (F : Frame κ) (u r : ℝ) (U : Finset Site) :
    Activity F u r →L[ℝ] Activity F u r :=
  ((keep (fun _ : Site => Slot.Mass F u) (· ∈ U)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((keep (fun X : SupportIndex => Support.Space F u r X.val) (fun X => X.val ⊆ U)).comp
      (ContinuousLinearMap.snd ℝ _ _))

set_option maxHeartbeats 700000 in
theorem clip_norm (U : Finset Site) : ‖clip F u r U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,Prod.norm_def]
  refine max_le ?_ ?_
  · exact ((keep (fun _ : Site => Slot.Mass F u) (· ∈ U)).le_of_opNorm_le
      (keep_norm _) x.1).trans (by rw [one_mul]; exact norm_fst_le x)
  exact ((keep (fun X : SupportIndex => Support.Space F u r X.val) (fun X => X.val ⊆ U)).le_of_opNorm_le
    (keep_norm _) x.2).trans (by rw [one_mul]; exact norm_snd_le x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
