module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One enlarged time interval contains the starting time and every displacement in the finite ladder. The physical shell index is controlled by the same interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}
    {b : Book κ} {g : Sphere}
    {L : Space Direction →ₗ[Direction] Direction} {G : Sphere → Matrix κ κ Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction}


def span (F : Frame κ) (B : ℕ) := (1+F.long)*(B+1)

omit [Fintype κ] in
theorem covers (F : Frame κ) (B : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (ht : T ≤ ((B:ℝ)+1)*W) (a : ℤ) (ha : |(a:ℝ)| ≤ B*W) :
    (T:ℝ) ≤ span F B * W ∧ |(a:ℝ)| ≤ span F B * W ∧
    ∀ j ≤ T, |((a+((F.long*j:ℕ):ℤ):ℤ):ℝ)| ≤ span F B * W := by
  have he : (span F B:ℝ) * W = ((B:ℝ)+1)*W+F.long*(((B:ℝ)+1)*W) := by
    rw [span,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    ring
  have hv : ((B:ℝ)+1)*W ≤ ((B:ℝ)+1)*W+F.long*(((B:ℝ)+1)*W) :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) F.long)
    (mul_nonneg (add_nonneg (Nat.cast_nonneg B) zero_le_one) hW))
  have hu : |(a:ℝ)| ≤ ((B:ℝ)+1)*W :=
    ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hW)
  rw [he]
  refine ⟨ht.trans hv,hu.trans hv,fun j hj => ?_⟩
  rw [Int.cast_add,Int.cast_natCast,Nat.cast_mul]
  refine (abs_add_le ..).trans (add_le_add hu ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ (F.long:ℝ)*j)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans ht) (Nat.cast_nonneg _)

omit [Fintype κ] in
theorem weaken (h : Bounded F b G U g T k δ R R) (hr : R ≤ A) :
    Bounded F b G U g T k δ A A :=
  ⟨fun j hj i => (h.1 j hj i).trans (Real.exp_le_exp.mpr (by linarith only [hr])),
    fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
