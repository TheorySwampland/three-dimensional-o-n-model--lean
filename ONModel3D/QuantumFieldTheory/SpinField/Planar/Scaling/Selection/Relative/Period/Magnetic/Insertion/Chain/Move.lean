module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Nodes
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Functional

/-! The affine law for the insertion extends to every linear combination of ordinary words, including invalid words on which the insertion vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)

open Letter.Period.Magnetic.Short (locations)
open Letter.Period.Magnetic.Short.Free (pins placed placed_center)
open Recovery.Local.Word (Reorders)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open scoped Classical
variable {J : Type} [CommRing J] [Algebra ℝ J] (I : Family → Point 2 → J)
    (hi : ∀ {v w : Family}, Reorders v w → ∀ y, I v y = I w y)
    (y : Point 2)

variable (hs : ∀ O : Family, Mark.Interior O → ∀ y, (∀ i, locations O i ≠ y) →
    ∀ g : Sphere, g.2.val^3 • I (Placement.place g.1 g.2 O) (g.1 + g.2.val • y) = I O y)

def move (g : Sphere) (x : Point 2) := g.1 + g.2.val • x

theorem apart_placed (g : Sphere) (O : Family) : Apart (move g y) (placed g O) ↔ Apart y O := by
  have hg : Function.Injective (move g) :=
    fun _ _ h => smul_right_injective _ g.2.property.ne' (add_left_cancel h)
  have hh : locations (placed g O) = move g ∘ locations O :=
    funext fun i => placed_center g O i
  rw [Apart,Apart,hh]
  constructor
  · rintro ⟨hi,hy⟩
    exact ⟨fun _ _ he => hi (congrArg (move g) he),fun i hi => hy i (congrArg (move g) hi)⟩
  exact fun ⟨hi,hy⟩ => ⟨hg.comp hi,fun i he => hy i (hg he)⟩

include hi hs

theorem pulse_placed (g : Sphere) {O : Family} (hw : Plain O) :
    g.2.val^3 • pulse I (move g y) (Mark.affine J g (word J O)) =
      pulse I y (word J O) := by
  have ht : Mark.affine J g (word J O) = word J (placed g O) := by
    rw [Mark.affine_product]
    rfl
  rw [ht,pulse_leaf I hi _ (show Plain (placed g O) from fun _ => rfl),
    pulse_leaf I hi y hw,apart_placed]
  split
  · rename_i h
    rw [Recovery.Seed.plain_placed hw g]
    exact hs O ⟨hw,h.1⟩ y h.2 g
  rw [smul_zero]

theorem pulse_affine (g : Sphere) (x : Space J) :
    g.2.val^3 • pulse I (move g y) (Mark.affine J g x) = pulse I y x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    have he : word J (Mark.Source.list id m) = AddMonoidAlgebra.single m (1 : J) := by
      rw [Mark.Source.list_word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,Multiset.map_id]
    have hh := pulse_placed I hi y hs g (Mark.Source.list_plain id m)
    rw [he] at hh
    exact hh
  | add _ _ hx hy => rw [map_add,map_add,map_add,smul_add,hx,hy]
  | smul _ _ hx => rw [map_smul,map_smul,map_smul,smul_comm,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
