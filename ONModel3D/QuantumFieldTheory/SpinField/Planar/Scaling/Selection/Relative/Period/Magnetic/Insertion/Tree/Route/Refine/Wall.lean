module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Scale

/-! The same character passes through every wall. Each coefficient extracted by a rear word has precisely the factor carried by the incoming state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine

open Finset
open Network.Flow (Item Family Sphere Within Legal Free)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old nodes mem_nodes parent nested smaller)
open Network.Flow.Room (Ratio)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {w : Family}

open Network.Flow.Mark (Book Leg Space token)
open QFTInfra.Foundation (Point)
variable {J : Type} [CommRing J] {α : Space J →ₐ[J] Space J}
    {c e : J} {x y u v : Space J} {z z' r r' : Branch (Space J) Sphere}

variable {κ : Type} [Fintype κ] [Algebra ℝ J] (b : Book κ)
    {V H : Space J →ₗ[J] J} (D : Module.End J (κ → J)) (D₁ : Matrix κ κ J)
    (hV : ∀ x, V (α x) = V x) (hH : ∀ x, H (α x) = H x)

omit [Algebra ℝ J] in
theorem combine (t : Template (Space J) J κ) (M : κ → κ → J)
    (L : κ → Space J →ₗ[J] J) (hc : ∀ j, L j x = c * L j y) :
    Factor α c (t.combine M L x) (t.combine M L y) := by
  change α (∑ i, (∑ j, M i j * L j x) • t.front i) =
    c • α (∑ i, (∑ j, M i j * L j y) • t.front i)
  rw [map_sum,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_smul,mul_sum]
  refine congrArg (· • α (t.front i)) (sum_congr rfl fun j _ => ?_)
  rw [hc,mul_left_comm]

omit [Fintype κ] [Algebra ℝ J] in
theorem Factor.left (h : Factor α c x y) (u : Space J) :
    Factor α c (u*x) (u*y) := by
  unfold Factor at *
  rw [map_mul,map_mul,h,mul_smul_comm]

include hV in
theorem erase (g : Sphere) (h : Factor α c x y) :
    Factor α c (b.erase V D g x) (b.erase V D g y) := by
  let t := physical b V V D 0 g
  exact h.sub (combine t t.dual t.rear (fun j => (h.left (b.rear J g j)).read hV))

include hH in
theorem inside (g : Sphere) (h : Factor α c x y) :
    let t := physical b H H D 0 g
    Factor α c (t.wall.inside x) (t.wall.inside y) := by
  let t := physical b H H D 0 g
  exact (combine t t.dual t.rear (fun j => (h.left (b.rear J g j)).read hH)).neg

include hV hH

theorem pass (g : Sphere) (k : Bool) (h : Scaled α c z z') :
    let t := physical b V H D D₁ g
    Scaled α c (t.wall.pass k g z) (t.wall.pass k g z') := by
  have hv := erase b D hV g h.base
  cases k
  · have hm := erase b D hV g h.missing
    have hc := erase b D hV g h.closed
    refine ⟨hv,?_,?_⟩
    · simp only [Wall.pass,Wall.across,Wall.first,Bool.false_eq_true,ite_false,add_zero]
      exact hm
    simp only [Wall.pass,Bool.false_eq_true,ite_false,add_zero]
    exact hc
  refine ⟨hv,?_,?_⟩
  · exact h.missing.add (hv.sub h.base)
  exact (erase b D hV g h.closed).add (inside b D hH g h.openPart)

theorem packet_scale (y : Point 2) (B : Spacing) (g : Sphere) (h : Scaled α c z z') (n : ℕ) :
    let t := physical b V H D D₁
    Scaled α c (packet t B y g z n) (packet t B y g z' n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pass b D D₁ hV hH (Book.sphere B g n) _ ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine
end
