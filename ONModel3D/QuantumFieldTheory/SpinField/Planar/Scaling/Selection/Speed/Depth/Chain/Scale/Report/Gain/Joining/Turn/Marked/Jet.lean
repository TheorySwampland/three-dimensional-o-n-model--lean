module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Value

/-! Propagate the relation through all Taylor orders with the original cutoff on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked


open Finset
open scoped Classical
open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)
open Precision.Seed (Bare Mark)
open Precision.Seed.Bare (track)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    {n k : ℕ}

open Precision.Seed (Inputs jet row row_eval coeff value completeTag project)
open Turn.Seed (equal_card paired_drop)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Inputs V (N (Mark F u r X))} {Q : Inputs V (N (Mark F u r Y))}
    (h : Turn.Seed.Moves g D E) (S : Source F u r θ V) {v : V}
    (e : X.image (site g.1) = Y)
    (hv : ∀ l m, Related θ g (P l m (fun _ => v)) (Q l m (fun _ => v)))

include h e hv

theorem jet_turn (l k m : ℕ) (hk : k ≤ n) :
    Related (width D.room (max n X.card) k) g
      (jet (D.operation n) (P l) k m (fun _ => v))
      (jet (E.operation n) (Q l) k m (fun _ => v)) := by
  induction k generalizing m with
  | zero =>
    simp only [jet,width_zero]
    exact hv l m
  | succ k ih =>
    have ht : k < max n X.card := hk.trans (le_max_left _ _)
    have hy : Y.card ≤ max n X.card := (equal_card e).symm.trans_le (le_max_right _ _)
    rw [Precision.Seed.next,Precision.Seed.next]
    refine Related.add (Related.smul ?_ _) (related_sum fun i _ => ?_)
    · have h₁ := pass D E ht (ih (m+1) (by omega))
      rw [show (D.operation n).relax k = D.pass (max n X.card) from rfl,
        show (E.operation n).relax k = E.pass (max n X.card) from by
          change E.pass (max n Y.card) = _
          rw [← equal_card e]]
      exact h₁
    have hb := channel h e (le_max_right _ _) hy ht i (ih (m-i) (by omega))
    have hu : ∀ (m' : ℕ) (he : m' = max n X.card) (hh : Y.card ≤ m'),
        (E.operation n).insert k i = (E.channel hh (ht.trans_eq he.symm) i).push →
        (E.operation n).insert k i = (E.channel hy ht i).push := by
      rintro _ rfl _ hh
      exact hh
    have hr := hu (max n Y.card) (congrArg (max n) (equal_card e).symm)
      (le_max_right _ _) (by simp only [Bare.operation,dite_eq_left
        (show k < max n Y.card from hk.trans (le_max_left _ _))])
    rw [hr]
    simp only [Bare.operation,dite_eq_left ht]
    exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
