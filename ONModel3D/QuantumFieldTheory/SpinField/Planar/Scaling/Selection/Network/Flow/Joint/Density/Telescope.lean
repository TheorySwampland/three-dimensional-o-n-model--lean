module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Wall
import Mathlib.Tactic.Abel

/-! Recover an arbitrary linear reading by cutting from either end of the same marked chain. -/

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
    (O : Space J →ₗ[J] J) (x : Space J) (g : Sphere)

theorem close (n : ℕ) :
    O x = O (b.packet L D F.ratio (F.sink n g) x n) +
      ∑ j ∈ Finset.range n, ∑ i,
        O (b.packet L D F.ratio (F.sink j g) (b.front J (F.sink (j+1) g) i) j) *
          D (fun k => L (b.rear J (F.sink (j+1) g) k * x)) i := by
  induction n with
  | zero => simp [Book.packet]
  | succ n ih =>
    rw [Finset.sum_range_succ,peel b L D F,← sequence_apply b L D F _ n
      (b.erase L D (F.sink (n+1) g) x),erase]
    simp only [map_sub,map_sum,map_smul,sequence_apply,observe,smul_eq_mul]
    rw [ih]
    have he (i : κ) := mul_comm (D (fun k => L (b.rear J (F.sink (n+1) g) k * x)) i)
      (O (b.packet L D F.ratio (F.sink n g) (b.front J (F.sink (n+1) g) i) n))
    simp only [he]
    abel

theorem remote (n : ℕ) :
    O x = O (b.packet L D F.ratio g x n) +
      ∑ j ∈ Finset.range n, ∑ i,
        O (b.front J (sphere F.ratio g j) i) *
          D (fun k => L (b.rear J (sphere F.ratio g j) k * b.packet L D F.ratio g x j)) i := by
  induction n with
  | zero => simp [Book.packet]
  | succ n ih =>
    rw [Finset.sum_range_succ,Book.packet,erase]
    simp only [map_sub,map_sum,map_smul,observe,smul_eq_mul]
    rw [ih]
    have he (i : κ) := mul_comm
      (D (fun k => L (b.rear J (sphere F.ratio g n) k * b.packet L D F.ratio g x n)) i)
      (O (b.front J (sphere F.ratio g n) i))
    simp only [he]
    abel

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
