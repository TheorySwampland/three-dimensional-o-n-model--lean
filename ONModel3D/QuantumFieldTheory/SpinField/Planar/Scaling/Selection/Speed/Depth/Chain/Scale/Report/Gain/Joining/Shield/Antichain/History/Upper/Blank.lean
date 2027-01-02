module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body

/-! On the empty observation region every marked kernel integrates over the empty set. Keep the original ordinary kernel and its natural pricing at all widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer
open Acceleration.Start.Local (region budget)
open Network.Volume (Space)
open scoped NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {X : Finset Site}
    {u r b K t : ℝ} {a θ η : Wide} {s : ℝ≥0} {w : Flow.Family}

open Precision.Seed (Bare)

variable [Fintype I] [DecidableEq I] [Fintype Z]

def emptyPatch (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] (F : Frame κ)
    (u r : ℝ) (η θ : Wide) : Patch I Z F u r ∅ η θ 0 where
  run _ _ _ _ _ _ := 0
  positive := le_rfl
  measured _ _ _ _ _ _ := measurable_const
  bound _ _ _ _ _ _ := by simp

theorem emptyPatch_priced : (emptyPatch I Z F u r η θ).Priced := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  simp only [emptyPatch,map_zero,_root_.zero_apply,mul_zero]

theorem patch_at_empty
    (G : Decision I) (E : Z → I → Input F T u r b η K s t)
    (hb : Bulk.Size F u r b) (hs : 0 < s) (hw : η.val < θ.val) (hK : 1 ≤ K)
    (ha : η.val ≤ a.val) (j : ℕ) (S : Finset I) (i : I) (z : Z) (w : Fiber F u r ∅) :
    (patch G E hb hs hw hK ∅).run a j S i z w =
      (emptyPatch I Z F u r η θ).run a j S i z w := by
  apply N.ext
  intro f
  rw [patch_eval G E hb hs hw hK ha]
  simp [region,emptyPatch]

def emptyBody (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z]
    (D : Bare F u r ∅ η θ K) (hn : D.Natural) : Body I Z F u r ∅ η θ K 0 where
  ordinary _ := D
  marked := emptyPatch I Z F u r η θ
  ordinary_priced _ := hn
  marked_priced := emptyPatch_priced

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
