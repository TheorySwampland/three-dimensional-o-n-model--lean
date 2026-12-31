module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Collect

/-! Reading any nonempty support of an assembled coefficient
returns the original support coefficient exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

theorem reverse (x : Site) (w : Fiber F u r {x}) :
    Start.relocate x (Support.single r (recenter x w)) = w := by
  apply Subtype.ext
  change Letter.Period.Magnetic.Placement.translate (r • embed x)
    (Letter.Period.Magnetic.Placement.translate (-(r • embed x)) w.val) = _
  simpa only [neg_neg] using shift_cancel (-(r • embed x)) w.val

theorem restored (x : Site) (w : Space F u r {x}) :
    Start.move F u r x (Support.toSingle r (home x w)) = w := by
  apply N.ext
  intro f
  simp only [Start.move,Support.toSingle,home,N.eval_reindex]
  exact congrArg (N.eval _ w) (Network.Table.ext fun z => by simp only [N.pre_apply,reverse])

variable {C : ℝ} (f : ∀ X : Finset Site, G [×n]→L[ℝ] Space F u r X)
    (ha : 0 < A) (hc : 0 ≤ C) (hf : ∀ X, weight A X * ‖f X‖ ≤ C)

theorem read_assemble (x : Fin n → G) (hX : X.Nonempty) :
    view F u r A X (assemble f ha hc hf x) = f X x := by
  by_cases h : X.card = 1
  · obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp h
    rw [view_singleton,singleton_apply,assemble_small,restored]
  have he := Finset.card_pos.mpr hX
  let Y : SupportIndex := ⟨X,by omega⟩
  rw [show view F u r A X = higher F u r A Y from view_higher Y,higher_apply,assemble_large,
    inv_smul_smul₀ (weight_pos ha _).ne']


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
