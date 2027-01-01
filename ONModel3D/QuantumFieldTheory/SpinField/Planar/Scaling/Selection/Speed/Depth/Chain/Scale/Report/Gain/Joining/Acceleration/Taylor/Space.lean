module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Cutoff

/-! A coefficient identity on every nonempty support recovers
the entire activity by separation of the support readings. -/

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

open Support (Space)
open scoped Classical

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {u r B t : ℝ} {η θ : Wide} {X : Finset Site}

set_option maxHeartbeats 600000

open Acceleration.Bundle (Expansion Activity view)
variable {v q K : ℝ} {a : ℕ}


theorem view_ext (hq : 0 < q) {x y : Activity F u r}
    (h : ∀ X : Finset Site, X.Nonempty → view F u r q X x = view F u r q X y) : x = y := by
  apply Prod.ext
  · apply lp.ext
    funext i
    have hh := h {i} (singleton_nonempty i)
    rw [Bundle.view_singleton,Bundle.singleton_apply,Bundle.singleton_apply] at hh
    simpa only [Bundle.home_move,Support.toSlot_single] using congrArg (Bundle.home i) hh
  apply lp.ext
  funext i
  have hi := i.property
  have hh := h i.val (card_pos.mp (by omega))
  rw [Bundle.view_higher,Bundle.higher_apply,Bundle.higher_apply] at hh
  have hw := (Bundle.weight_pos hq i.val).ne'
  simpa only [smul_inv_smul₀ hw] using congrArg (fun x => Bundle.weight q i.val • x) hh

theorem coefficient_eq (e : ℕ → Expansion F u r q V) (p : Expansion F u r q V)
    (n : ℕ) (x : Fin n → ℝ × V) (ht : ‖t‖ < 1)
    (h : ∀ X : Finset Site, X.Nonempty → ∀ y : Sheet ℕ (Space F u r X),
      (∀ k, y k = (e k).terms X n x) → evaluate _ t y = p.terms X n x)
    (u₀ : Sheet ℕ (Activity F u r))
    (hu : ∀ k, u₀ k = (e k).series.terms n x) :
    evaluate _ t u₀ = p.series.terms n x := by
  apply view_ext p.positive
  intro X hn
  rw [p.reading hn,← map_eval ht]
  exact h X hn _ (fun k => by
    rw [Bundle.repeat_apply,id_eq,hu,(e k).reading hn])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
