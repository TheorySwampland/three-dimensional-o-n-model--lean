module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry

/-! At the unit sphere the cut program applies exactly the complementary projection of the feedback chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable (D : Module.End J (κ → J))

def entry (i j : κ) : J := D (Pi.single j 1) i

def key {s : Diagram.Shape} (v : Cut.Key s κ) := entry D v.2.2.1 v.2.2.2

def sphere (B : Spacing) (q : Sphere) (j : ℕ) : Sphere :=
  (q.1,⟨q.2.val * B.val^j,mul_pos q.2.property (pow_pos B.property _)⟩)

variable [Fintype κ]

def erase (q : Sphere) (y : Space J) : Space J :=
  y - ∑ i, (∑ j, entry D i j * L (b.rear J q j * y)) • b.front J q i

def packet (B : Spacing) (q : Sphere) (y : Space J) : ℕ → Space J
  | 0 => y
  | n+1 => b.erase L D (sphere B q n) (packet B q y n)

def rule (B : Spacing) (a : Leg → Space J) : Item → Space J → Space J
  | .inl x, y => a x * y
  | .inr (z,r,n), y => b.packet L D B (z,r) y (n+1)

omit [Algebra ℝ J] in
theorem apply_entry (x : κ → J) (i : κ) :
    D x i = ∑ j, entry D i j * x j := by
  rw [apply_vector,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

variable {F : Frame κ} {b}

theorem erase_unit (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (y : Space J) :
    b.erase L D Frame.unit y = (panel F L D hd).rest y := by
  change _ = y - fill (column F J) (D (top F L y))
  rw [erase,fill_apply]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [apply_entry,front_unit he]
  refine congrArg (· • _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [rear_unit L he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
