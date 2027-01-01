module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Mask
import Mathlib.Tactic.Abel

/-! Subtract one compactly supported copy of the normalization for each nominal leg. -/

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

open Letter.Period.Magnetic.Short (locations)
open Joint.Density.Annulus (Total)
open Flow.Mark (Interior)
open Recovery.Local.Word (Reorders)
variable {J : Type} [CommRing J] [Algebra ℝ J]
    (F N) (L : Space J →ₗ[J] J) (I : Family → Point 2 → J)
    (hI : ∀ {u v : Family}, Reorders u v → ∀ y, I u y = I v y)

def offset (F : Network.Flow.Frame κ) (N : Tuning κ) (w : Family) (z : J) (y : Point 2) :=
  (∑ i, unitTest F N (socket (w.2 i)) y) • z

theorem offset_total (w : Family) (z : J) :
    Total Set.univ (offset F N w z) (w.1 • z) := by
  have ht := Weak.sum univ (fun i _ => unit_total F N (socket (w.2 i)) z)
  unfold offset
  simpa only [sum_const,card_univ,Fintype.card_fin,Finset.sum_smul] using ht

include hI in
theorem corrected (n : ℕ) (c : J) (hw : Interior w) (y : Point 2) :
    test (charge F N n y) L (Chain.pulse I y) c (word J w) =
      (if ∀ i, width F N n * (w.2 i).first < radius (y-locations w i) then I w y else 0) -
      offset F N w (c * Mark.moment L w) y := by
  rw [test_word _ _ _ _ hw.1,coefficient,cost,charge_mass F N n hw.1,
    neg_mul,smul_mul_assoc,← sub_eq_add_neg]
  refine congrArg₂ (fun x z : J => x-z) ?_ rfl
  simp only [keep,charge_zero F N n hw.1]
  split
  · rename_i h
    rw [one_mul]
    refine Chain.pulse_word I hI y hw fun i hi => ?_
    have ht := (mul_pos (width_pos F N n) (w.2 i).first_pos).trans (h i)
    rw [hi,sub_self,Mobius.Table.radius_zero] at ht
    exact lt_irrefl _ ht
  exact zero_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
