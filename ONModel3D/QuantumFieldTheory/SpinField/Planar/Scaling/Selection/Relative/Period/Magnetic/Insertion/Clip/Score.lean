module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Count
import Mathlib.Tactic.Abel

/-! A sum over physical legs ignores all chain fragments. Removing one mark divides the sum without changing its value. -/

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

variable [AddCommMonoid T] (f : Mark.Leg → T)

def fee : Item → T := Sum.elim f (fun _ => 0)
def score (w : Family) : T := ∑ i, fee f (w.2 i)

theorem score_join (w v : Family) : score f (join w v) = score f w + score f v := by
  change ∑ i : Fin (w.1+v.1), fee f (Fin.append w.2 v.2 i) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,score]

theorem score_sift (s : Set (Sphere × Item)) (g : Sphere) (w : Family) :
    score f (sift s g w) = ∑ i, if (g,w.2 i) ∈ s then fee f (w.2 i) else 0 := by
  have he : univ.image (Room.back s g w) = Room.selected s g w :=
    (Room.selected s g w).image_orderEmbOfFin_univ rfl
  rw [← sum_filter]
  change _ = ∑ i ∈ Room.selected s g w, fee f (w.2 i)
  rw [← he,sum_image (Room.back s g w).injective.injOn]
  rfl

theorem score_each (s : Sphere → Item → Item) (g : Sphere) (w : Family)
    (hs : ∀ x, fee f (s g x) = fee f x) : score f (each s g w) = score f w :=
  sum_congr rfl fun _ _ => hs _

theorem score_drop (hc : Cut F.protect F.ratio.val w g n a) :
    score f (unmark F.ratio.val F.ratio.property g w) = score f w := by
  rw [unmark,score_join,innerPart,outerPart,
    score_each f _ _ _ (fun x => by cases x <;> rfl),
    score_each f _ _ _ (fun x => by cases x <;> rfl),
    score_sift,score_sift,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = a
  · subst i
    have hh : fee f (w.2 a) = 0 := by
      obtain ⟨d,k,he,_,_⟩ := hc.mark
      rw [he]
      rfl
    simp only [hh,ite_self,zero_add]
  rcases hc.mark.position hc.ratio (hc.legal hi) with hl|hr
  · obtain ⟨h₁,h₂⟩ := hl.mem hc.ratio
    rw [ite_eq_left h₁,ite_eq_right h₂,add_zero]
  obtain ⟨h₁,h₂⟩ := hr.mem hc.ratio
  rw [ite_eq_right h₁,ite_eq_left h₂,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
