module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Redraw
import Mathlib.Tactic.Linarith

/-! The moving distinguished input leaves the program unchanged, including which factors are closed before its branch reaches the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Network.Diagram (Branch Data Shape BranchInside)
open Network.Diagram.Forest (IsParent children roots)

variable {s : Shape} {x y : Data s} {α β κ : Type}

theorem children_eq (h : ∀ i j, BranchInside A B x i j ↔ BranchInside A B y i j)
    (p : Option (Branch s)) : children A B x univ p = children A B y univ p := by
  ext i
  rw [Diagram.Forest.mem_children,Diagram.Forest.mem_children]
  cases p <;> simp only [IsParent,h]

theorem program_eq [Fintype κ] (S : Cut.Scheme s α β κ)
    (h : ∀ i j, BranchInside A B x i j ↔ BranchInside A B y i j) :
    S.program A B x = S.program A B y := by
  have he (n) : S.build A B x n = S.build A B y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i
      rw [Cut.Scheme.build,Cut.Scheme.build,ih]
      cases i with
      | inl i => rfl
      | inr i => rw [Cut.Scheme.step,Cut.Scheme.step,children_eq h]
  rw [Cut.Scheme.program,Cut.Scheme.program,roots,roots,children_eq h,Cut.Scheme.branch,
    Cut.Scheme.branch,he]

variable {q : Diagram.Leg (form (kinds w))}

theorem redraw_center (hq : (Tree.data w).1 q = t) :
    (redraw w t u).1 q = u := by
  have he := redraw_item (w := w) (t := t) (u := u) (.inl q)
  rw [Tree.item,Tree.item,hq,changeLeg,ite_eq_left rfl] at he
  exact Sum.inl.inj he

theorem redraw_loc (ha : 1 ≤ A) (hb : 1 ≤ B) (hw : Legal A B w.2)
    (hq : (Tree.data w).1 q = t) {a : Cut.Atom (form (kinds w))} (h : a ≠ .inl q) :
    Geometry.loc B (redraw w t u) a = Geometry.loc B (Tree.data w) a := by
  cases a with
  | inl i =>
    have hn : Tree.item (Tree.data w) (.inl i) ≠ .inl t := by
      rw [← hq]
      exact (Tree.item_injective ha hb hw).ne (fun he => h (congrArg Sum.inl (Sum.inl.inj he)))
    have hh := redraw_item (w := w) (t := t) (u := u) (.inl i)
    rw [changeLeg,ite_eq_right hn] at hh
    exact congrArg Item.center hh
  | inr i =>
    obtain ⟨i,j,p,k⟩ := i
    have hh := redraw_item (w := w) (t := t) (u := u) (.inr i)
    rw [Tree.item,Tree.item,changeLeg,ite_eq_right (by simp)] at hh
    have he := Sum.inr.inj hh
    have h₁ := (Prod.mk.inj he).1
    have h₂ := (Prod.mk.inj (Prod.mk.inj he).2).1
    rw [Geometry.loc,Geometry.loc,Geometry.scale,Geometry.scale,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
