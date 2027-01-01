module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base

/-! Propagate the derivative through the entire forest. The resulting scalar is the derivative of the printed reading at the next jet order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset Network Network.Flow
open Network.Flow.Mark (Book Leg Space token)
open Network.Flow.Mark.Tree (nodes mem_nodes product branch_induction mem_children)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {κ : Type} {n : ℕ}
variable [Fintype κ] (b : Book κ)
    {W : Test (n+1)} {V H : Test n}
    {D' : Module.End (Jet ℂ (n+1)) (κ → Jet ℂ (n+1))}
    {D : Module.End (Jet ℂ n) (κ → Jet ℂ n)} {D₁ : Matrix κ κ (Jet ℂ n)}
    {x : Words (n+1)} {v d : Words n}

theorem tangent_prod {s : Finset Item} {f : Item → Words (n+1)}
    {p : Item → Branch (Words n) Flow.Sphere}
    (hs : ∀ i ∈ s, Tangent (f i) (p i).base (p i).total) :
    Tangent (∏ i ∈ s, f i) (∏ i ∈ s, p i).base (∏ i ∈ s, p i).total := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact Tangent.one
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (hs i (mem_insert_self ..)).mul (ih fun j hj => hs j (mem_insert_of_mem hj))

variable (y : Point 2) (h : Adjacent W V H) (hd : Dual D' D D₁)
    {F : Frame κ} {w : Flow.Family}
    (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)

include h hd hf hw

theorem tangent_state :
    let z := sample b V H D D₁ y F w
    Tangent (b.state W D' F w) z.base z.total := by
  let R := rule (physical b V H D D₁) (token _) F.ratio y
  let p := states R F.protect F.ratio.val (nodes w)
  obtain ⟨f,hs,he⟩ := b.evaluates W D' hf hw
  have hp : ∀ i ∈ nodes w, Tangent (f i) (p i).base (p i).total := by
    refine branch_induction hf.one F.ratio_ge fun i hi ih => ?_
    have h₁ : p i = R i (product F.protect F.ratio.val (nodes w) p (some i)) :=
      solves R hf.one F.ratio_ge i hi
    rw [hs i hi,h₁]
    exact tangent_rule b h hd y (z := product _ _ _ p (some i))
      (tangent_prod ih) F.ratio i
  rw [he]
  exact tangent_prod (p := p) (fun i hi => hp i (mem_children.mp hi).1)

theorem total_eq :
    (Template.read V H).total (sample b V H D D₁ y F w) = Jet.dot n (W (b.state W D' F w)) :=
  (tangent_state b y h hd hf hw W V H h).2

theorem total_printed {R : Flow.Family → Jet ℂ (n+1)} (hr : b.Printed W D' F R)
    (ht : F.Tuned w) :
    (Template.read V H).total (sample b V H D D₁ y F w) = Jet.dot n (R w) := by
  rw [total_eq b y h hd hf hw,b.state_eq W D' hr hw ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
