module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Projection

/-! Covariance of the complementary cut follows from invariance of the front and rear spans. The Gram inverse is unchanged throughout a packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Recovery.Letter.Restart.Symmetry (Signed)
open Orbit (Invariant)
open Critical (Spacing)

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] {b : Book κ}
    {F : Frame κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {g : Signed (Fin 2)}
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y) (hs : Similar L)
    (hi : Invariant b J) (hg : Keeps L g)

include hi hg

theorem test_signed (q : Sphere) {z : Space J} (hz : b.test L q z = 0) :
    b.test L q (sign J g z) = 0 := by
  funext j
  obtain ⟨a,ha⟩ := hi.rear q g⁻¹ j
  rw [test_apply,← Orbit.cancel g (b.rear J q j),← map_mul,hg,← ha,
    fill_apply,Finset.sum_mul,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc,map_smul,← test_apply,hz,Pi.zero_apply,smul_zero]

include he hd hs

theorem sign_erase (q : Sphere) (y : Space J) :
    sign J g (b.erase L D q y) = b.erase L D q (sign J g y) := by
  refine erase_unique he hd hs _ _ _ (test_signed hi hg q (test_erase he hd hs q y)) ?_
  rw [← map_sub,erase_apply,sub_sub_cancel]
  exact (hi.front q).range g _

theorem sign_packet (B : Spacing) (q : Sphere) (y : Space J) (n : ℕ) :
    sign J g (b.packet L D B q y n) = b.packet L D B q (sign J g y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packet,packet,sign_erase he hd hs hi hg,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
