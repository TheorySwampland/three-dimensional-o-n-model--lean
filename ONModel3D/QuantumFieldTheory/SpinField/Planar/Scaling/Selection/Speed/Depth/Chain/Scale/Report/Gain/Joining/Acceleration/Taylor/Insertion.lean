module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Recipe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Result
import Mathlib.Tactic.Linarith

/-! A convergent expansion of the undamped kernel gives the
same expansion of every damped insertion in the recipe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function


open Network Network.Flow MeasureTheory
open Acceleration.Bundle (Sheet get repeatAlong)
open Letter.Period.Magnetic (N)
open Start (Insertion Source)
open Support (Space)
open scoped Classical

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {u r B t : ℝ} {η θ : Wide} {X : Finset Site}
    {D : ℕ → Insertion F u r X η θ B} {A : Insertion F u r X η θ B}
    (S : Source F u r θ V)

set_option maxHeartbeats 600000


def Tracks {B₁ : ℝ} (D : ℕ → Insertion F u r X η θ B) (A : Insertion F u r X η θ B₁) (t : ℝ) :=
  ∀ (a : Wide) (i : ℕ) w, HasSum (fun n : ℕ => (t/2)^n • (D n).run a i w) (A.run a i w)

theorem represents (ht : ‖t‖ < 1) (hd : Tracks D A t) :
    Represents (fun n => (D n).recipe S) (A.recipe S) t := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro n k i
    by_cases hk : k < max n X.card
    · refine ⟨(max n X.card:ℕ) * Start.factor B (θ.val-η.val)^(i+1),fun m => ?_⟩
      simp only [Insertion.recipe,Insertion.operation,dite_eq_left hk]
      exact ((D m).channel _ hk i).bound
    refine ⟨0,fun m => ?_⟩
    simp only [Insertion.recipe,Insertion.operation,dite_eq_right hk]; simp
  intro n k i v
  by_cases hk : k < max n X.card
  · simp only [Insertion.recipe,Insertion.operation,dite_eq_left hk]
    refine push_sum (by rw [norm_div]; norm_num at ht ⊢; linarith) ?_ v
    intro w
    have he := (hd (Start.width A.room (max n X.card) (k+1)) i w).const_smul
      (Start.damp F ((θ.val-η.val)/max n X.card) (Start.chart w).val)
    exact he.congr_fun fun m => smul_comm _ _ _
  simp only [Insertion.recipe,Insertion.operation,dite_eq_right hk]; simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
