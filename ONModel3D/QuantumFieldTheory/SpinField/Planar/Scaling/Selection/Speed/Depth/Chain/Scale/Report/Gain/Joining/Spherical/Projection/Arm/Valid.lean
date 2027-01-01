module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Point
import Mathlib.Tactic.Linarith

/-! Check the new chain against every inherited occurrence. Its hole
contains the whole old support, so no same-chart condition is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {M : Model F}

theorem protect (hw : Anchor w) (n : ℕ) (hg : g.Protected D B)
    (ht : ∀ i, dist (g.point i) w + D*g.finalScale B i < hw.factor*(a.val/D)) :
    (grow w hw a n g).Protected D B := by
  cases n with
  | zero => exact hg
  | succ n =>
    intro i j hij
    change Fin (g.word.1+1) at i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j =>
        right; right
        rw [Graph.Enclosed,head,hole,next_final,next_point]
        exact ht j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        right; left
        rw [Graph.Enclosed,head,hole,next_final,next_point]
        exact ht i
      | succ j =>
        simp only [Graph.Separate,Graph.Enclosed]
        exact hg fun h => hij (congrArg Fin.succ h)

theorem inside (hw : Anchor w) (hg : g.Internal D B)
    (hl : D*(hw.factor*(a.val*B^n)) ≤ 1) : (grow w hw a (n+1) g).Internal D B := by
  intro i
  change Fin (g.word.1+1) at i
  cases i using Fin.cases with
  | zero =>
    rw [head,last]
    change D*(hw.factor*(a.val*B^n)) ≤ dist w (-prepend hw.pole g.pole 0)
    rw [cons_zero]
    exact hl.trans hw.length
  | succ i =>
    rw [next_final,next_point,next_pole]
    exact hg i

theorem native (hw : Anchor w) (a : Spacing) (n : ℕ)
    (h : ∀ i, (g.word.2 i).marks ≠ 0 → radius (g.word.2 i).center ≤ 2) :
    ∀ i, ((grow w hw a n g).word.2 i).marks ≠ 0 →
      radius ((grow w hw a n g).word.2 i).center ≤ 2 := by
  cases n with
  | zero => exact h
  | succ n =>
    intro i
    change Fin (g.word.1+1) at i
    cases i using Fin.cases with
    | zero =>
      intro _
      change radius (prepend (shell hw.center a n) g.word.2 0).center ≤ 2
      rw [cons_zero]
      exact hw.bounded
    | succ i =>
      rw [next_item]
      exact h i

variable {u : I → Space} {q : J → Space} {x : I} {y : J}

theorem old (h : M.Valid u s {x} g) (i : Fin g.word.1) :
    dist (g.point i) (u x) + M.guard*g.finalScale F.ratio.val i ≤ M.radius*s := by
  obtain ⟨j,hj,he⟩ := h.2.2.2.2 i
  rwa [mem_singleton.mp hj] at he

theorem valid (h : M.Valid u s {x} g) (hw : Anchor (u x))
    (ha : ∃ j : ℤ, a.val = F.period^j) (n : ℕ) (ht : M.radius*s < hw.factor*(a.val/M.guard))
    (hl : ∀ k, n = k+1 → M.guard*(hw.factor*(a.val*F.ratio.val^k)) ≤ 1)
    (he : dist (u x) (q y) + M.radius*s ≤ M.radius*r)
    (hr : ∀ k, n = k+1 → dist (u x) (q y) + M.guard*(hw.factor*(a.val*F.ratio.val^k)) ≤ M.radius*r) :
    M.Valid q r {y} (grow (u x) hw a n g) := by
  refine ⟨tuned (n := n) (a := a) (g := g) _ hw ha h.1,protect hw n h.2.1 (fun i => (old h i).trans_lt ht),
    ?_,native hw a n h.2.2.2.1,?_⟩
  · cases n with
    | zero => exact h.2.2.1
    | succ n => exact inside hw h.2.2.1 (hl n rfl)
  have hp (i : Fin g.word.1) :
      dist (g.point i) (q y) + M.guard*g.finalScale F.ratio.val i ≤ M.radius*r := by
    linarith only [old h i,he,dist_triangle (g.point i) (u x) (q y)]
  intro i
  refine ⟨y,mem_singleton_self _,?_⟩
  cases n with
  | zero => exact hp i
  | succ n =>
    change Fin (g.word.1+1) at i
    cases i using Fin.cases with
    | zero =>
      rw [head,last]
      exact hr n rfl
    | succ i =>
      rw [next_point,next_final]
      exact hp i

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
