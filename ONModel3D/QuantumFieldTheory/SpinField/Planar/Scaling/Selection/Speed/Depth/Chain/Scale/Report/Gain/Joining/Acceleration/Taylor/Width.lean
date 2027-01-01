module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Source
import Mathlib.Tactic.Positivity

/-! At each support use the lifted recipe above its first
possible nonzero order. The cost is independent of the new index. -/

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

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000


def price (B : ℝ) (η θ : Wide) := 2*(2*Start.Recipe.rate (2*Start.factor B (θ.val-η.val)))

theorem price_pos (hB : 1 ≤ B) (h : η.val < θ.val) : 0 < price B η θ := by
  have hp := one_pos.trans_le (Start.factor_one hB (sub_pos.mpr h))
  unfold price Start.Recipe.rate
  positivity

def pieces (D : ℕ → Insertion F u r X η θ B) (k : ℕ) :
    FormalMultilinearSeries ℝ (ℝ × V) (Space F u r X) := fun n =>
  if X.card ≤ n then
    (coordinate (Space F u r X) k).compContinuousMultilinearMap
      ((recipe (fun i => (D i).recipe S)).series n)
  else 0

theorem pieces_bound (D : ℕ → Insertion F u r X η θ B)
    (hx : X.Nonempty) (hc : ∀ x, ‖S.column x‖ ≤ B)
    (hb : 2*Real.exp θ.val ≤ B) (k n : ℕ) :
    ‖pieces S D k n‖ ≤ price B η θ ^ n := by
  have hp := price_pos (D 0).one (D 0).room
  rw [pieces]
  split
  · rename_i hn
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (coordinate_bound _)).trans
        ((cost (fun i => (D i).cost_recipe S hx hc hb)).series_bound hn))
  rw [norm_zero]
  positivity

theorem pieces_eval {B₁ : ℝ} {A : Insertion F u r X η θ B₁} (he : B₁ = B)
    (ht : ‖t‖ < 1) (hd : Tracks D A t)
    (n : ℕ) (a : ℝ) (x : V) (v : Sheet ℕ (Space F u r X))
    (hv : ∀ k, v k = pieces S D k n (fun _ => (a,x))) :
    evaluate _ t v = (A.recipe S).series n (fun _ => (a,x)) := by
  subst B₁
  by_cases hn : X.card ≤ n
  · have he : v = (recipe (fun i => (D i).recipe S)).series n (fun _ => (a,x)) := by
      apply lp.ext
      funext k
      rw [hv,pieces,ite_eq_left hn]
      rfl
    rw [he]
    exact evaluate_series (represents S ht hd) ht n a x
  have he : v = 0 := by
    apply lp.ext
    funext k
    rw [hv,pieces,ite_eq_right hn]
    rfl
  rw [he,map_zero,(A.register S).order (lt_of_not_ge hn)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
