module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Result
import Mathlib.Tactic.Positivity

/-! Specialize the microscopic series to one independent
source vector at each site, with a uniform bound in the size
of the support. -/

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

variable {C K : ℝ}

variable {B : ℝ} (S : Start.Source F v r θ G) (hv : v ≤ u)

def rate (B : ℝ) (η θ : Wide) := 2*(2*Start.Recipe.rate (Start.factor B (θ.val-η.val)))

theorem rate_pos (hB : 1 ≤ B) (hη : η.val < θ.val) : 0 < rate B η θ := by
  have ht : 0 < Start.factor B (θ.val-η.val) :=
    one_pos.trans_le (Start.factor_one hB (sub_pos.mpr hη))
  unfold rate Start.Recipe.rate
  positivity

def source (T : Finset Site → Prop) (hs : ∀ x, T {x})
    (hn : ∀ X, T X → X.Nonempty)
    (I : ∀ X, T X → Start.Insertion F v r X η θ B)
    (hc : ∀ x, ‖S.column x‖ ≤ B) (hb : 2*Real.exp θ.val ≤ B) :
    StartData F u r G (rate B η θ) where
  keep := T
  single := hs
  column X h := (extend F r hv X).comp ((I X h).column S)
  shell X h := larger hv ((I X h).shell S (hn X h) hc hb)

theorem inserted {T : Finset Site → Prop} (hs : ∀ x, T {x}) (hn : ∀ X, T X → X.Nonempty)
    (I : ∀ X, T X → Start.Insertion F v r X η θ B)
    (hc : ∀ x, ‖S.column x‖ ≤ B) (hb : 2*Real.exp θ.val ≤ B)
    (hA : 1 ≤ A) (hK : 0 < rate B η θ) (hη : η.val ≤ θ.val)
    {J : G →L[ℝ] Sheet Site (Mass F u)}
    (h : ∀ x y, Support.toSlot r (extend F r (S.lower.trans hv) {0}
      (Start.drop F (r/2) r {0} hη (S.column x y))) = J y x) (y : G) :
    ((source S hv T hs hn I hc hb).expansion hA hK).series.terms 1 (fun _ => (0,y)) =
      (J y,0) := by
  refine StartData.first _ hA hK (fun x z => ?_) y
  change home x (extend F r hv {x} ((I {x} (hs x)).column S z)) = _
  rw [Start.Insertion.column_apply,read_local]
  exact h x z


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
