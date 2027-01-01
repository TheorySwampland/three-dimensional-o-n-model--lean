module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add

/-! Transport all insertion orders, using that the register on the
two sides has the same initial cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

variable {μ : N (Token F u r X)} {ν : N (Token F u r Y)}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V) {w : V}

theorem equal_card (e : X.image (site g.1) = Y) : X.card = Y.card :=
  e ▸ (card_image_of_injective X (site g.1).injective).symm

theorem Rotates.jet (ho : Rotates g D E) (e : X.image (site g.1) = Y)
    {l : ℕ} (hw : Related θ g (S.seed X l (fun _ => w)) (S.seed Y l (fun _ => w)))
    (k m : ℕ) (hk : k ≤ n) :
    Related (width D.room (max n X.card) k) g
      ((D.operation n).jet (S.seed X l) k m (fun _ => w))
      ((E.operation n).jet (S.seed Y l) k m (fun _ => w)) := by
  induction k generalizing m with
  | zero =>
    simp only [Operation.jet,width_zero]
    split
    · exact hw
    exact related_zero
  | succ k ih =>
    have ht : k < max n X.card := hk.trans (le_max_left _ _)
    have hy : Y.card ≤ max n X.card := (equal_card e).symm.trans_le (le_max_right _ _)
    rw [Operation.jet_successor,Operation.jet_successor]
    refine Related.add (Related.smul ?_ _) (related_sum fun i _ => ?_)
    · have h₁ := related_pass D E ht (ih (m+1) (by omega))
      rw [show (D.operation n).relax k = D.pass (max n X.card) from rfl,
        show (E.operation n).relax k = E.pass (max n X.card) from by
          change E.pass (max n Y.card) = _
          rw [← equal_card e]]
      exact h₁
    have hb := ho.channel (le_max_right _ _) hy ht i (ih (m-i) (by omega))
    have hu : ∀ (m' : ℕ) (he : m' = max n X.card) (hh : Y.card ≤ m'),
        (E.operation n).insert k i = (E.channel hh (ht.trans_eq he.symm) i).push →
        (E.operation n).insert k i = (E.channel hy ht i).push := by
      rintro _ rfl _ hh
      exact hh
    have hr := hu (max n Y.card) (congrArg (max n) (equal_card e).symm)
      (le_max_right _ _) (by simp only [Insertion.operation,dite_eq_left
        (show k < max n Y.card from hk.trans (le_max_left _ _))])
    rw [hr]
    simp only [Insertion.operation,dite_eq_left ht]
    exact hb

theorem Rotates.series (ho : Rotates g D E) (e : X.image (site g.1) = Y)
    (hw : ∀ l, Related θ g (S.seed X l (fun _ => w)) (S.seed Y l (fun _ => w)))
    (n : ℕ) (t : ℝ) :
    Paired η g ((D.recipe S).series n (fun _ => (t,w)))
      ((E.recipe S).series n (fun _ => (t,w))) := by
  rw [Recipe.series_eval,Recipe.series_eval]
  refine paired_sum fun l _ => Paired.smul (paired_sum fun k hk => Paired.smul ?_ _) _
  have hh := ho.jet S e (hw l) k (n-l-k) (n := n) (by have := mem_range.mp hk; omega)
  simp only [Insertion.recipe,ContinuousLinearMap.comp_apply,← equal_card e]
  exact paired_drop (width_lower ..) (related_select e hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
