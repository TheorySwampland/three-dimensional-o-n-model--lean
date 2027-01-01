module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place

/-! Place each mark by the same affine transformation as its template.
Similarity of the word functional carries this through every erasure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Letter.Period.Magnetic.Placement (place shift)
open Critical (Spacing)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] (b : Book κ) (L : Space J →ₗ[J] J)
    (g : Sphere)

def position (q : Sphere) : Sphere := (g.2.val • q.1 + g.1,g.2*q.2)

theorem position_sphere (B : Spacing) (q : Sphere) (n : ℕ) :
    position g (sphere B q n) = sphere B (position g q) n :=
  Prod.ext rfl (Subtype.ext (mul_assoc _ _ _).symm)

omit [Algebra ℝ J] in
theorem pattern_position (p : Pattern) (τ : Spacing) (q : Sphere) :
    affine J g (word J (p.at τ q)) = word J (p.at τ (position g q)) := by
  rw [affine_product]
  change (∏ i : Fin p.size, token J
    (g.1 + g.2.val • (q.1 + q.2.val • p.point i),g.2*(τ*q.2),p.color i)) =
      ∏ i : Fin p.size, token J
        (g.2.val • q.1 + g.1 + (g.2.val*q.2.val) • p.point i,τ*(g.2*q.2),p.color i)
  refine Finset.prod_congr rfl fun i _ => congrArg (token J) (Prod.ext ?_ ?_)
  · dsimp only
    rw [smul_add,smul_smul,← add_assoc,add_comm g.1]
  exact Prod.ext (Subtype.ext (mul_left_comm _ _ _)) rfl

theorem front_position (q : Sphere) (k : κ) :
    affine J g (b.front J q k) = b.front J (position g q) k := by
  simp only [front,map_sum,map_smul,pattern_position]

theorem rear_position (q : Sphere) (k : κ) :
    affine J g (b.rear J q k) = b.rear J (position g q) k := by
  simp only [rear,map_sum,map_smul,pattern_position]

variable [Fintype κ] (D : Module.End J (κ → J)) (ha : Similar L)
include ha

theorem affine_erase (q : Sphere) (x : Space J) :
    affine J g (b.erase L D q x) = b.erase L D (position g q) (affine J g x) := by
  have hm (j : κ) : L (b.rear J (position g q) j * affine J g x) = L (b.rear J q j * x) := by
    rw [← rear_position,← map_mul,ha]
  simp only [erase,map_sub,map_sum,map_smul,front_position,hm]

theorem affine_packet (B : Spacing) (q : Sphere) (x : Space J) (n : ℕ) :
    affine J g (b.packet L D B q x n) = b.packet L D B (position g q) (affine J g x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packet,packet,b.affine_erase L g D ha,ih,position_sphere]

theorem affine_rule (B : Spacing) (i : Item) (x : Space J) :
    b.rule L D B (token J) (shift g.1 (i.scale g.2)) (affine J g x) =
      affine J g (b.rule L D B (token J) i x) := by
  rcases i with ⟨z,r,c⟩ | ⟨z,r,n⟩
  · change token J (g.2.val • z + g.1,g.2*r,c) * _ = affine J g (token J (z,r,c) * x)
    rw [map_mul,affine_token,add_comm]
    rfl
  exact (b.affine_packet L g D ha B (z,r) x (n+1)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
