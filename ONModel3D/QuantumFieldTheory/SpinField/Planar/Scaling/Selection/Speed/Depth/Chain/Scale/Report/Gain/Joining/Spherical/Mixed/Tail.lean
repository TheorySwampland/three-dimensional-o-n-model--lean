module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Transport
import Mathlib.Tactic.Abel

/-! The uncut outer segment of a chain is itself an ordinary packet,
started one level above the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
  (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
  (B : Spacing) (q : Sphere)

def erase (q : Sphere) : Module.End J (Space J) where
  toFun := b.erase L D q
  map_add' x y := by
    simp only [Book.erase,mul_add,map_add,sum_add_distrib,add_smul]
    abel
  map_smul' c y := by
    simp only [Book.erase,mul_smul_comm,map_smul,smul_sub,RingHom.id_apply,← smul_sum,smul_assoc]

theorem sphere_add (m n : ℕ) :
    Book.sphere B (Book.sphere B q m) n = Book.sphere B q (m+n) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change q.2.val * B.val^m * B.val^n = q.2.val * B.val^(m+n)
  rw [pow_add,mul_assoc]

def packet : ℕ → Module.End J (Space J)
  | 0 => 1
  | n+1 => (erase b L D (Book.sphere B q n)).comp (packet n)

theorem packet_apply (y : Space J) (n : ℕ) :
    packet b L D B q n y = b.packet L D B q y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packet,LinearMap.comp_apply,ih]
    rfl

def tail (n i : ℕ) :=
  packet b L D B (Book.sphere B q (i+1)) (n-(i+1))

theorem tail_last (n : ℕ) (y : Space J) : tail b L D B q (n+1) n y = y := by
  rw [tail,Nat.sub_self]
  rfl

theorem tail_succ {i n : ℕ} (hi : i < n) (y : Space J) :
    tail b L D B q (n+1) i y =
      erase b L D (Book.sphere B q n) (tail b L D B q n i y) := by
  rw [tail,show n+1-(i+1) = n-(i+1)+1 by omega,packet,LinearMap.comp_apply,sphere_add,
    Nat.add_sub_of_le hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
