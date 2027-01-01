module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Contact
import Mathlib.Tactic.Abel

/-! Any local charge follows the insertion point. On the opposite half only the newly attached template has charge. -/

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

open Insertion.Chain (down up)
variable [AddCommMonoid T] {f : Mark.Leg → T} (hf : Fit F)
    (hc : Cut F.protect F.ratio.val w g n a)

variable (h : At F N y f)

include h in
theorem no_fee (hv : ∀ x ∈ nodes v, x.marks = 0 →
    radius (y-x.center) ≤ F.pit N (socket x) → False) : score f v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have hh := hv _ (mem_nodes.mpr ⟨i,rfl⟩)
  generalize v.2 i = x at hh ⊢
  cases x with
  | inl l => exact Classical.byContradiction fun hn => hh rfl (h l hn)
  | inr _ => rfl

include h hf hc

theorem true_side (hy : hit y g = true) (i : Fin F.ends.count) :
    score f (down F w g i) = score f w ∧
    score f (up F w g i) = score f ((F.ends.inner i).at F.ends.unit g) := by
  have he : score f (outerPart F.ratio.val F.ratio.property g w) = 0 :=
    no_fee h fun _ hx hm hr => Bool.false_ne_true ((Insertion.Tree.Route.Clear.outer_pit hf hr hc hx hm).symm.trans hy)
  have hu : score f ((F.ends.outer i).at F.ends.unit g) = 0 :=
    no_fee h fun _ hx _ hr => Bool.false_ne_true ((Insertion.Tree.Route.Clear.outer_template hf hr i hx).symm.trans hy)
  rw [down,up,score_join,score_join,he,hu,zero_add,add_zero]
  have ht := score_drop f hc
  rw [unmark,score_join,he,add_zero] at ht
  exact ⟨ht,rfl⟩

theorem false_side (hy : hit y g = false) (i : Fin F.ends.count) :
    score f (up F w g i) = score f w ∧
    score f (down F w g i) = score f ((F.ends.outer i).at F.ends.unit g) := by
  have he : score f (innerPart F.ratio.val g w) = 0 :=
    no_fee h fun _ hx _ hr => Bool.false_ne_true (hy.symm.trans (Insertion.Tree.Route.Clear.inner_pit hf hr hc hx))
  have hu : score f ((F.ends.inner i).at F.ends.unit g) = 0 :=
    no_fee h fun _ hx _ hr => Bool.false_ne_true (hy.symm.trans (Insertion.Tree.Route.Clear.inner_template hf hr i hx))
  rw [down,up,score_join,score_join,he,hu,zero_add,add_zero]
  have ht := score_drop f hc
  rw [unmark,score_join,he,zero_add] at ht
  exact ⟨ht,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
