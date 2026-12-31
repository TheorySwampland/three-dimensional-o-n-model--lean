module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Move

/-! Scale a sphere, its physical template and a single erasure simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable (a : Spacing)

def motion (q : Sphere) : Sphere := (a.val • q.1,a*q.2)

theorem sphere_motion (B : Spacing) (q : Sphere) (j : ℕ) :
    motion a (sphere B q j) = sphere B (motion a q) j :=
  Prod.ext rfl (Subtype.ext (mul_assoc _ _ _).symm)

theorem motion_pattern (p : Pattern) (τ : Spacing) (q : Sphere) :
    Slot.shrinkBy a (p.at τ q) = p.at τ (motion a q) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Sum.inl (a.val • (q.1 + q.2.val • p.point i),a*(τ*q.2),p.color i) =
    (Sum.inl (a.val • q.1 + (a.val*q.2.val) • p.point i,τ*(a*q.2),p.color i) : Item)
  rw [smul_add,smul_smul]
  exact congrArg Sum.inl (Prod.ext rfl (Prod.ext (Subtype.ext (mul_left_comm _ _ _)) rfl))

theorem move_front (q : Sphere) (k : κ) :
    move J a (b.front J q k) = b.front J (motion a q) k := by
  simp only [front,map_sum,map_smul,move_word,motion_pattern]

theorem move_rear (q : Sphere) (k : κ) :
    move J a (b.rear J q k) = b.rear J (motion a q) k := by
  simp only [rear,map_sum,map_smul,move_word,motion_pattern]

variable [Fintype κ] (D : Module.End J (κ → J))
    (ha : ∀ y, L (move J a y) = L y)

include ha

theorem move_erase (q : Sphere) (x : Space J) :
    move J a (b.erase L D q x) = b.erase L D (motion a q) (move J a x) := by
  have hm (j : κ) : L (b.rear J (motion a q) j * move J a x) = L (b.rear J q j * x) := by
    rw [← move_rear,← map_mul,ha]
  simp only [erase,map_sub,map_sum,map_smul,move_front,hm]

theorem move_packet (B : Spacing) (q : Sphere) (x : Space J) (n : ℕ) :
    move J a (b.packet L D B q x n) = b.packet L D B (motion a q) (move J a x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packet,packet,b.move_erase L a D ha,ih,sphere_motion]

theorem move_rule (B : Spacing) (i : Item) (x : Space J) :
    b.rule L D B (token J) (i.scale a) (move J a x) = move J a (b.rule L D B (token J) i x) := by
  rcases i with z | ⟨z,r,n⟩
  · rw [rule,map_mul,move_token]
    rfl
  exact (b.move_packet L a D ha B (z,r) x (n+1)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
