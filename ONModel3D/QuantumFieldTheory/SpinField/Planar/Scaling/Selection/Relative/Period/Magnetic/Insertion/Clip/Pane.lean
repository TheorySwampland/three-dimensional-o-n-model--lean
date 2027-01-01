module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Compute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! On the complementary region the only clipped legs in a capped word belong to its template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Network.Flow.Joint.Density (pointSet indexed tipAt)
open Flow.Room (slot_eq)
open Filter MeasureTheory
open Flow.Mark (Leg)
open scoped Classical
variable {ι : Type}

open Motor (capped tip)
open Flow.Room (Pane)
open Insertion.Tree.Route.Clear (pit_hit pit_miss inner_template outer_template)
variable {k : Bool} {i : Fin F.ends.count} (hf : Fit F) (hw : Pane F k w g)

def half (g : Sphere) (k : Bool) := {y | hit y g = !k}

theorem half_measurable (g : Sphere) (k : Bool) : MeasurableSet (half g k) := by
  have hm : MeasurableSet {y | radius (y-g.1) < g.2.val} :=
    (isOpen_lt (Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  cases k
  · simpa only [half,hit,Bool.not_false,decide_eq_true_eq] using hm
  have he : half g true = {y | radius (y-g.1) < g.2.val}ᶜ := by
    ext y
    exact decide_eq_false_iff_not
  rw [he]
  exact hm.compl

theorem tip_pos (w : Family) (g : Sphere) (k : Bool) (i : Fin F.ends.count)
    (j : Fin (Motor.word F k i).size) :
    (capped F k i (w,g)).2 ((tips F k i (w,g)).pos j) = tip F k i j (w,g) := by
  change (Fin.append w.2 ((Motor.word F k i).at F.ends.unit g).2 (Fin.natAdd w.1 j)) = _
  erw [Fin.append_right]
  rfl

include hf in
theorem tips_in (i : Fin F.ends.count) (j : Fin (Motor.word F k i).size) :
    holes F N (tips F k i (w,g)).unit j ⊆ half g k := by
  intro z hz
  unfold holes Pins.unit Weak.region at hz
  rw [tip_pos] at hz
  cases k
  · exact inner_template hf hz.le i (mem_nodes.mpr ⟨j,rfl⟩)
  exact outer_template hf hz.le i (mem_nodes.mpr ⟨j,rfl⟩)

include hf hw

theorem pane_score {f : Mark.Leg → PairScore} (h : At F N y f) (hy : y ∈ half g k) :
    score f w = 0 := by
  apply no_fee h
  intro x hi hm hr
  obtain ⟨j,rfl⟩ := mem_nodes.mp hi
  cases k
  · have hs : Room.Outside F.protect F.ratio.val g (w.2 j) := hw.position j
    have h₀ : (w.2 j).hole F.protect = 0 := by
      cases he : w.2 j with
      | inl _ => rfl
      | inr _ => rw [he] at hm; exact (Nat.succ_ne_zero _ hm).elim
    have he := hs.resolve_right (by
      rw [h₀]
      exact not_lt_of_ge (add_nonneg (Room.radial_pos ..) (mul_pos hf.pos g.2.property).le))
    have ht := pit_miss hf hr ((add_le_add
      (le_mul_of_one_le_left g.2.property.le hf.one) le_rfl).trans_lt he)
    exact Bool.false_ne_true (ht.symm.trans hy)
  have hi : Inside F.protect F.ratio.val g (w.2 j) := hw.position j
  exact Bool.false_ne_true ((show hit y g = false from hy).symm.trans
    (pit_hit hf hr (hi.localAt (Room.of_fit hf))))

theorem tips_score (i : Fin F.ends.count) {f : Mark.Leg → PairScore}
    (h : At F N y f) (hy : y ∈ half g k) :
    score f (capped F k i (w,g)) =
      ∑ j, f ((capped F k i (w,g)).2 ((tips F k i (w,g)).pos j)).pin := by
  change score f (join w ((Motor.word F k i).at F.ends.unit g)) = _
  rw [score_join,pane_score hf hw h hy,zero_add,plain_score _ (Pattern.plain _ _ _)]
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (fun x : Item => f x.pin) (tip_pos w g k i j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
