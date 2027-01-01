module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Sum

/-! Write the physical front words and the two rear functionals using the same finite template menu as the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset Network Network.Flow
open Network.Flow.Mark (Book Leg Space token)
open Network.Flow.Mark.Tree (nodes mem_nodes product branch_induction mem_children)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (V H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (D₁ : Matrix κ κ J) (y : Point 2)
    {w : Flow.Family} {F : Frame κ}

variable {g : Flow.Sphere} {n : ℕ} {a : Fin w.1}

theorem front_menu (he : F.ends = b.ends) (g : Flow.Sphere) (l : κ) :
    b.front J g l = ∑ i, algebraMap ℝ J (F.ends.right l i) •
      word (token J) ((F.ends.inner i).at F.ends.unit g) := by
  rw [he]
  exact b.front_eq J g l

theorem rear_menu (he : F.ends = b.ends) (g : Flow.Sphere) (l : κ) (x : Space J) :
    V (b.rear J g l * x) = ∑ i, algebraMap ℝ J (F.ends.left l i) *
      V (word (token J) ((F.ends.outer i).at F.ends.unit g) * x) := by
  rw [he,b.rear_eq,sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,map_smul,smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
