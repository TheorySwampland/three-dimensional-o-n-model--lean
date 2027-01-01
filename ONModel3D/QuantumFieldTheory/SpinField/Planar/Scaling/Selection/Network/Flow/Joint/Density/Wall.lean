module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Shells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Split a packet at its innermost complementary projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark (Space Book)
open Mark.Book (sphere)
open scoped Classical Matrix

namespace Wall

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ)

def observe (g : Sphere) (x : Space J) : κ → J :=
  D fun i => L (b.rear J g i * x)

theorem erase (g : Sphere) (x : Space J) :
    b.erase L D g x = x - ∑ i, observe b L D g x i • b.front J g i := by
  simp only [observe,Book.apply_entry]
  rfl

def cut (g : Sphere) : Module.End J (Space J) where
  toFun := b.erase L D g
  map_add' := by
    intro x y
    simp only [Book.erase,mul_add,map_add,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c x
    simp only [Book.erase,mul_smul_comm,map_smul,smul_sub,
      Finset.smul_sum,RingHom.id_apply]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Finset.smul_sum,smul_eq_mul,mul_smul]

def sequence (g : Sphere) : ℕ → Module.End J (Space J)
  | 0 => 1
  | n+1 => (cut b L D (sphere F.ratio g n)).comp (sequence g n)

theorem sequence_apply (g : Sphere) (n : ℕ) (x : Space J) :
    sequence b L D F g n x = b.packet L D F.ratio g x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sequence,LinearMap.comp_apply,ih,Book.packet]
    rfl

def inward (g : Sphere) (n : ℕ) := sequence b L D F (F.sink n g) n

omit [Fintype κ] in
theorem advance (g : Sphere) (n k : ℕ) :
    sphere F.ratio (F.sink (n+1) g) (k+1) = sphere F.ratio (F.sink n g) k := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.ratio.val^(-((n+1 : ℕ):ℤ)) * g.2.val * F.ratio.val^(k+1) =
    F.ratio.val^(-(n:ℤ)) * g.2.val * F.ratio.val^k
  rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,pow_succ,pow_succ,
    mul_inv]
  have hp := F.ratio.property.ne'
  field_simp

theorem peel (g : Sphere) (n k : ℕ) (x : Space J) :
    b.packet L D F.ratio (F.sink (n+1) g) x (k+1) =
      b.packet L D F.ratio (F.sink n g) (b.erase L D (F.sink (n+1) g) x) k := by
  induction k with
  | zero =>
    have he (s : Sphere) : sphere F.ratio s 0 = s :=
      Prod.ext rfl (Subtype.ext ((congrArg (s.2.val * ·) (pow_zero F.ratio.val)).trans (mul_one _)))
    simp only [Book.packet,he]
  | succ k ih =>
    rw [Book.packet,advance,ih]
    rfl

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
