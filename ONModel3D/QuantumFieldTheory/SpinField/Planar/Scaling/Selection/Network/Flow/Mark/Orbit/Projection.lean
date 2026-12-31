module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Sign
import Mathlib.RingTheory.FiniteType

/-! At every sphere the erased state is the unique state with vanishing rear readings differing from the input by a front combination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Recovery.Letter.Restart.Symmetry (Signed)
open Orbit (Invariant)

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] {b : Book κ}
    {F : Frame κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}

def test (b : Book κ) (L : Space J →ₗ[J] J) (q : Sphere) : Space J →ₗ[J] κ → J :=
  LinearMap.pi fun i => L.comp (LinearMap.mul J _ (b.rear J q i))

omit [Fintype κ] in
theorem test_apply (q : Sphere) (y : Space J) (i : κ) :
    b.test L q y i = L (b.rear J q i * y) := rfl

theorem erase_apply (q : Sphere) (y : Space J) :
    b.erase L D q y = y - fill (b.front J q) (D (b.test L q y)) := by
  rw [erase,fill_apply]
  simp only [apply_entry D,test_apply]

variable (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y) (hs : Similar L)

include he hs

theorem test_fill (q : Sphere) (a : κ → J) :
    b.test L q (fill (b.front J q) a) = gram F L a := by
  funext i
  rw [test_apply,fill_apply,Finset.mul_sum,map_sum,apply_entry]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul,gram_entry_at he hs,mul_comm]

include hd

theorem test_erase (q : Sphere) (y : Space J) :
    b.test L q (b.erase L D q y) = 0 := by
  rw [erase_apply,map_sub,test_fill he hs,hd,sub_self]

theorem erase_unique (q : Sphere) (y z : Space J) (hz : b.test L q z = 0)
    (hy : y - z ∈ LinearMap.range (fill (J := J) (b.front J q))) :
    z = b.erase L D q y := by
  obtain ⟨a,ha⟩ := hy
  have hi : Function.Injective (gram F L) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (fun x => ⟨D x,hd x⟩)
  have hi' : a = D (b.test L q y) := hi (by
    rw [hd,← test_fill he hs q a,ha,map_sub,hz,sub_zero])
  rw [erase_apply,← hi',ha,sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
