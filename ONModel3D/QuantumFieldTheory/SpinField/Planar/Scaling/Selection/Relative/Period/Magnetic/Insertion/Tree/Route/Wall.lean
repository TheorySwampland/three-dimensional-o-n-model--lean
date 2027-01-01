module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Variation
import Mathlib.Tactic.Abel

/-! The derivative of the ordinary clearing map is exactly the total component of a packet, independently of which side contains the new point. -/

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

theorem wall_total (V H : Test n) (D : Module.End (Jet ℂ n) (κ → Jet ℂ n))
    (D₁ : Matrix κ κ (Jet ℂ n)) (g : Flow.Sphere) (v d : Words n) :
    let c := physical b V H D D₁ g
    d - ∑ i, (∑ j, variation b V H D D₁ g v d i j) • b.front _ g i =
      c.wall.erase d + c.wall.inside v + c.wall.inverse v := by
  change _ = d - (∑ i, (∑ j, Book.entry D i j * V (b.rear _ g j * d)) • b.front _ g i) +
    -(∑ i, (∑ j, Book.entry D i j * H (b.rear _ g j * v)) • b.front _ g i) +
    ∑ i, (∑ j, D₁ i j * V (b.rear _ g j * v)) • b.front _ g i
  simp only [variation,mul_add,sum_add_distrib,Finset.sum_neg_distrib,neg_smul,add_smul]
  abel

variable (h : Adjacent W V H) (hd : Dual D' D D₁) {z : Branch (Words n) Flow.Sphere}
    (y : Point 2)

include h hd

theorem tangent_wall (hx : Tangent x z.base z.total) (g : Flow.Sphere) (k : Bool) :
    let p := (physical b V H D D₁ g).wall.pass k g z
    Tangent (b.erase W D' g x) p.base p.total := by
  have ht := hx.sub (combination b h hd hx g)
  rw [wall_total] at ht
  exact ht

theorem tangent_packet (hx : Tangent x z.base z.total) (B : Spacing)
    (g : Flow.Sphere) (m : ℕ) :
    let p := packet (physical b V H D D₁) B y g z m
    Tangent (b.packet W D' B g x m) p.base p.total := by
  induction m with
  | zero => exact hx
  | succ m ih => exact tangent_wall b h hd ih (Mark.Book.sphere B g m) _

theorem tangent_rule (hx : Tangent x z.base z.total) (B : Spacing) (i : Item) :
    let p := rule (physical b V H D D₁) (token _) B y i z
    Tangent (b.rule W D' B (token _) i x) p.base p.total := by
  rcases i with i|⟨c,r,m⟩
  · exact (Tangent.leg i).mul hx
  exact tangent_packet b h hd y hx B (c,r) (m+1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
