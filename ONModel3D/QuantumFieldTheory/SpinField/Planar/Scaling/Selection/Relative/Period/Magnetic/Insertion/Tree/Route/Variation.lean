module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Coefficient
import Mathlib.Tactic.Ring

/-! On each wall the variation has three terms. These come from the incoming state, the reading against the outer word, and the entries of the inverse pairing. -/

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

structure Dual (D' : Module.End (Jet ℂ (n+1)) (κ → Jet ℂ (n+1)))
    (D : Module.End (Jet ℂ n) (κ → Jet ℂ n)) (D₁ : Matrix κ κ (Jet ℂ n)) : Prop where
  base : ∀ i j, Book.entry D i j = Jet.project n (Book.entry D' i j)
  dot : ∀ i j, D₁ i j = -Jet.dot n (Book.entry D' i j)

def variation (b : Book κ) (V H : Test n)
    (D : Module.End (Jet ℂ n) (κ → Jet ℂ n)) (D₁ : Matrix κ κ (Jet ℂ n))
    (g : Flow.Sphere) (v d : Words n) (i j : κ) :=
  -(D₁ i j * V (b.rear _ g j * v)) + Book.entry D i j *
    (H (b.rear _ g j * v) + V (b.rear _ g j * d))

variable (h : Adjacent W V H) (hd : Dual D' D D₁) (hx : Tangent x v d)
include h hd hx

theorem entry_pair (g : Flow.Sphere) (i j : κ) :
    let z := Book.entry D' i j * W (b.rear _ g j * x)
    Book.entry D i j * V (b.rear _ g j * v) = Jet.project n z ∧
    variation b V H D D₁ g v d i j = Jet.dot n z := by
  have hr : Tangent (b.rear _ g j * x) (b.rear _ g j * v) (b.rear _ g j * d) := by
    simpa only [zero_mul,zero_add] using (Tangent.rear b g j).mul hx
  obtain ⟨h₁,h₂⟩ := hr W V H h
  dsimp only
  rw [variation,map_mul (Jet.project n),Jet.dot_mul,← h₁,← h₂,hd.dot,hd.base]
  exact ⟨rfl,by ring⟩

theorem combination (g : Flow.Sphere) :
    Tangent (∑ i, (∑ j, Book.entry D' i j * W (b.rear _ g j * x)) • b.front (Jet ℂ (n+1)) g i)
      (∑ i, (∑ j, Book.entry D i j * V (b.rear _ g j * v)) • b.front (Jet ℂ n) g i)
      (∑ i, (∑ j, variation b V H D D₁ g v d i j) • b.front (Jet ℂ n) g i) := by
  refine Tangent.sum (fun i _ => ?_)
  let z := ∑ j, Book.entry D' i j * W (b.rear _ g j * x)
  have hc : (∑ j, Book.entry D i j * V (b.rear _ g j * v)) = Jet.project n z := by
    unfold z
    rw [map_sum]
    exact sum_congr rfl fun j _ => (entry_pair b h hd hx g i j).1
  have ht : (∑ j, variation b V H D D₁ g v d i j) = Jet.dot n z := by
    unfold z
    rw [map_sum]
    exact sum_congr rfl fun j _ => (entry_pair b h hd hx g i j).2
  simpa only [smul_zero,add_zero] using (Tangent.front b g i).smul hc ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
