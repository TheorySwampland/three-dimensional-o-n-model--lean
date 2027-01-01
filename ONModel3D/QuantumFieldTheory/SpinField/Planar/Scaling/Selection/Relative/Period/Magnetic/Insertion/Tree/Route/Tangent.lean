module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Physical
public import UniqueCFT.Analysis.Rigidity.Arc.Derivative
import Mathlib.Tactic.Ring

/-! Test a vector of magnetic words against arbitrary pairs of adjacent jet readings. The product rule uses the word identity under adjoining a fixed set of ordinary legs, without assuming multiplicativity of either reading. -/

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

abbrev Words (n : ℕ) := Space (Jet ℂ n)
abbrev Test (n : ℕ) := Words n →ₗ[Jet ℂ n] Jet ℂ n

structure Adjacent (W : Test (n+1)) (V H : Test n) : Prop where
  base : ∀ w, V (Mark.word _ w) = Jet.project n (W (Mark.word _ w))
  dot : ∀ w, H (Mark.word _ w) = Jet.dot n (W (Mark.word _ w))

def Tangent (x : Words (n+1)) (v d : Words n) : Prop :=
  ∀ W V H, Adjacent W V H →
    V v = Jet.project n (W x) ∧ H v + V d = Jet.dot n (W x)

variable {W : Test (n+1)} {V H : Test n}
    {x y : Words (n+1)} {v d u e : Words n}

theorem Adjacent.adjoin (h : Adjacent W V H) (w : Flow.Family) :
    Adjacent (W.comp (LinearMap.mul _ _ (Mark.word _ w)))
      (V.comp (LinearMap.mul _ _ (Mark.word _ w)))
      (H.comp (LinearMap.mul _ _ (Mark.word _ w))) := by
  constructor
  · intro z
    simpa only [Mark.word_join] using! h.base (join w z)
  intro z
  simpa only [Mark.word_join] using! h.dot (join w z)

namespace Tangent

theorem zero : Tangent (0 : Words (n+1)) 0 0 := by
  intro W V H _
  simp

theorem word (w : Flow.Family) :
    Tangent (Mark.word (Jet ℂ (n+1)) w) (Mark.word (Jet ℂ n) w) 0 := by
  intro W V H h
  rw [map_zero,add_zero]
  exact ⟨h.base w,h.dot w⟩

theorem one : Tangent (1 : Words (n+1)) 1 0 := by
  have he (k : ℕ) : Mark.word (Jet ℂ k) vacant = 1 :=
    Finset.prod_of_isEmpty (ι := Fin 0) _
  simpa only [he] using word (n := n) vacant

theorem leg (a : Leg) : Tangent (token (Jet ℂ (n+1)) a) (token (Jet ℂ n) a) 0 := by
  let w : Flow.Family := ⟨1,fun _ => .inl a⟩
  have he (k : ℕ) : Mark.word (Jet ℂ k) w = token (Jet ℂ k) a := by
    change (∏ _ : Fin 1, token (Jet ℂ k) a) = _
    simp
  simpa only [he] using word (n := n) w

theorem shift (hx : Tangent x v d) (h : Adjacent W V H) :
    Adjacent (W.comp (LinearMap.mul _ _ x)) (V.comp (LinearMap.mul _ _ v))
      (H.comp (LinearMap.mul _ _ v) + V.comp (LinearMap.mul _ _ d)) := by
  constructor
  · intro w
    change V (v * Mark.word _ w) = Jet.project n (W (x * Mark.word _ w))
    rw [mul_comm v,mul_comm x]
    exact (hx _ _ _ (h.adjoin w)).1
  intro w
  change H (v * Mark.word _ w) + V (d * Mark.word _ w) = Jet.dot n (W (x * Mark.word _ w))
  rw [mul_comm v,mul_comm d,mul_comm x]
  exact (hx _ _ _ (h.adjoin w)).2

theorem mul (hx : Tangent x v d) (hy : Tangent y u e) :
    Tangent (x*y) (v*u) (d*u+v*e) := by
  intro W V H h
  obtain ⟨h₁,h₂⟩ := hy _ _ _ (hx.shift h)
  exact ⟨h₁,by rw [map_add,← add_assoc]; exact h₂⟩

end Tangent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
