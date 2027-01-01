module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Menu

/-! Both readings of either side of a cut use the frame coefficients. In particular the term on the opposite side differentiates the same finite menu. -/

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

open Network.Flow.Room (Cut inner_small upper_template)
open Network.Flow (innerPart outerPart join)

variable (h : Cut F.protect F.ratio.val w g n a) (hf : Fit F) (he : F.ends = b.ends)
local notation "t" => physical b V H D D₁
local notation "L" => Template.read V H
local notation "x₀" => sample b V H D D₁ y F (innerPart F.ratio.val g w)
local notation "P" => exterior t (token J) F.protect F.ratio y w a g
local notation "up" => (fun i => sample b V H D D₁ y F
  (join (outerPart F.ratio.val F.ratio.property g w) (Pattern.at (F.ends.inner i) F.ends.unit g)))
local notation "down" => (fun i => sample b V H D D₁ y F
  (join (innerPart F.ratio.val g w) (Pattern.at (F.ends.outer i) F.ends.unit g)))

include h hf he

theorem upper_physical (l : κ) :
    V (P (Branch.leaf (b.front J g l))).base =
      ∑ i, algebraMap ℝ J (F.ends.right l i) * V (up i).base ∧
    (L).root (P (Branch.leaf (b.front J g l))) =
      ∑ i, algebraMap ℝ J (F.ends.right l i) * (L).root (up i) := by
  exact upper_sum t (token J) y V H (fun i => algebraMap ℝ J (F.ends.right l i))
    h (fun i => (F.ends.inner i).at F.ends.unit g)
    (fun i => (F.ends.inner i).plain _ _) (fun i => (hf.inner i).legal g)
    (inner_small hf g) (l := l) (front_menu b he g l)

theorem lower_physical (l : κ) :
    (t g).rear l (x₀).base = ∑ i, algebraMap ℝ J (F.ends.left l i) * V (down i).base ∧
    (t g).moved l (x₀).base = ∑ i, algebraMap ℝ J (F.ends.left l i) * H (down i).base ∧
    Context.cap (t g) x₀ l = ∑ i, algebraMap ℝ J (F.ends.left l i) * (L).root (down i) := by
  refine lower_sum t (token J) y V H (fun i => algebraMap ℝ J (F.ends.left l i))
    h (fun i => (F.ends.outer i).at F.ends.unit g)
    (fun i => (F.ends.outer i).plain _ _) (fun i => (hf.outer i).legal g)
    (fun i j => ?_) (l := l) (rear_menu b V he g l) (rear_menu b H he g l)
  have hh : g.2.val < 7/4*g.2.val :=
    lt_mul_of_one_lt_left g.2.property (by norm_num)
  exact (add_lt_add_left hh _).trans (upper_template hf g i j).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
