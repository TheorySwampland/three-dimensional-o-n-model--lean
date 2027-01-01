module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical

/-! Projecting the insertion state to its base gives the ordinary physical magnetic state on every legal diagram. -/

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

def baseHom (E : Type) [CommRing E] : Branch E Flow.Sphere →* E where
  toFun := Branch.base
  map_one' := rfl
  map_mul' _ _ := rfl

theorem base_packet (B : Spacing) (q : Flow.Sphere) (x : Branch (Space J) Flow.Sphere) (n : ℕ) :
    (packet (physical b V H D D₁) B y q x n).base = b.packet V D B q x.base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packet,Book.packet]
    change b.erase V D _ (packet _ _ _ _ _ _).base = _
    rw [ih]

theorem base_rule (B : Spacing) (i : Item) (x : Branch (Space J) Flow.Sphere) :
    (rule (physical b V H D D₁) (token J) B y i x).base =
      b.rule V D B (token J) i x.base := by
  rcases i with i|⟨z,r,n⟩
  · rfl
  exact base_packet b V H D D₁ y B (z,r) x (n+1)

theorem base_eq (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    (sample b V H D D₁ y F w).base = b.state V D F w := by
  let R := rule (physical b V H D D₁) (token J) F.ratio y
  let f := states R F.protect F.ratio.val (nodes w)
  let u := fun i => (f i).base
  have he (p) : (product F.protect F.ratio.val (nodes w) f p).base =
      product F.protect F.ratio.val (nodes w) u p :=
    map_prod (baseHom (Space J)) _ _
  refine Mark.Tree.Evaluates.unique ⟨u,?_,he none⟩ (b.evaluates V D hf hw) hf.one F.ratio_ge
  intro i hi
  have hh : f i = R i (product F.protect F.ratio.val (nodes w) f (some i)) :=
    solves R hf.one F.ratio_ge i hi
  change (f i).base = _
  rw [hh]
  unfold R
  rw [base_rule,he]

theorem base_printed {R : Flow.Family → J} (hr : b.Printed V D F R)
    (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) :
    V (sample b V H D D₁ y F w).base = R w := by
  rw [base_eq b V H D D₁ y hf hw,b.state_eq V D hr hw ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
