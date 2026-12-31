module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Local
import Mathlib.Tactic.Linarith

/-! An exterior may contain older enclosing chains. Its membership in the exterior span is obtained by substituting at one small central leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

open Slot (ValidLocal Local)
open QFTInfra.Foundation (radius)

variable {F} {u : ℝ} {v w O : Family}

structure Remote (F : Frame κ) (O : Family) : Prop where
  legal : Legal F.protect F.ratio.val O.2
  tuned : F.Tuned O
  clear : ∀ i, Tree.Clear F.protect F.ratio.val (O.2 i)

omit [Fintype κ] in
theorem Remote.insert (hO : Remote F O) (h : Fit F) (hu : u < 1/2)
    (hw : ValidLocal F u w) :
    Tree.Insertion F.protect F.ratio.val (Tree.nodes O) (Tree.nodes w) (Tree.Surround F.protect) := by
  apply Tree.opening h.one F.ratio_ge
  · intro i hi
    obtain ⟨i,rfl⟩ := Tree.mem_nodes.mp hi
    exact hO.clear i
  intro j hj
  obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp hj
  exact hw.unit h.one hu j

omit [Fintype κ] in
theorem Remote.join (hO : Remote F O) (h : Fit F) (hu : u < 1/2)
    (hw : ValidLocal F u w) :
    Legal F.protect F.ratio.val (Flow.join O w).2 :=
  Legal.join hO.legal hw.1 fun i j => (hO.clear i).free (hw.unit h.one hu j)

theorem plain (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) (hp : Plain w) :
    b.state L D F w = word J w :=
  (b.evaluates L D h hw).unique
    (Tree.evaluates_plain h.one F.ratio_ge hp hw (fun _ => mul_one _)) h.one F.ratio_ge

def Socket (O : Family) (V : Space J →ₗ[J] J) : Prop :=
  ∀ y z, Tree.Encloses F.protect F.ratio.val (Tree.nodes O) (Tree.Surround F.protect)
    (b.rule L D F.ratio (token J)) y z → L z = V y

theorem socket_plain (h : Fit F) (hO : Remote F O) (hp : Plain O) :
    b.Socket L D (F := F) O (view L O) := by
  intro y z hz
  have he := (b.evaluates L D h hO.legal).clear (Tree.plain_clear F.protect hp) y
  rw [hz.unique he h.one F.ratio_ge,b.plain L D h hO.legal hp]
  rfl

theorem socket_read (h : Fit F) (hu : u < 1/2) (hO : Remote F O)
    (hw : ValidLocal F u w) {V : Space J →ₗ[J] J} (hv : b.Socket L D (F := F) O V) :
    L (b.state L D F (join O w)) = V (b.state L D F w) := by
  have he := b.evaluates L D h (hO.join h hu hw)
  rw [Tree.nodes_join] at he
  exact hv _ _ ((hO.insert h hu hw).graft h.one F.ratio_ge he (b.evaluates L D h hw.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
