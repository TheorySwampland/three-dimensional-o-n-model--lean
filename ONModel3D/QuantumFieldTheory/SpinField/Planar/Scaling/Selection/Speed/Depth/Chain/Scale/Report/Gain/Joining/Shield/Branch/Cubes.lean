module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Interior
import Mathlib.Tactic.Linarith

/-! A strict input subcell fits inside its parent with a margin of
one scale. A root born earlier cannot lie in this parent because
climbing through the required cells would reach a second stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

variable {X M : Type} {R : Register X} {a : ℕ → ℕ} {L D : ℕ}
    {V : ℕ → Finset X} {P : Placement R M}

structure Cubes (P : Placement R M) (V : ℕ → Finset X) (D : ℕ) where
  grid : ℕ → Mesh X
  radius : ℕ → ℝ
  scale : ℕ → ℝ
  positive : ∀ j, 0 < scale j
  grows : ∀ j, 2*scale j ≤ scale (j+1)
  size : ∀ j, (grid j).Capacity D
  thick : ∀ j, scale j + radius j ≤ (grid j).radius
  covers : ∀ j i, i ∈ V j → i ∈ (grid j).cells
  inside : ∀ j m, dist (P.pos m) ((grid j).center (P.cell j m)) ≤ radius j
  spacing : ∀ j x y, x ≠ y → 2*radius j ≤ dist ((grid j).center x) ((grid j).center y)
  top : ∃ n, ∀ j, n ≤ j → V j = ∅
  support : ∀ j x, x ∈ V j → x ∉ R.stops j →
    R.parent j x ∈ V (j+1) ∧
    dist ((grid j).center x) ((grid (j+1)).center (R.parent j x)) +
      radius j + scale j ≤ radius (j+1)

namespace Cubes

variable (C : Cubes P V D)

include C in
theorem reaches (m : M) (j : ℕ) (hj : P.cell j m ∈ V j) :
    ∃ k ≥ j, P.cell k m ∈ R.stops k := by
  obtain ⟨n,hn⟩ := C.top
  suffices hs : ∀ l j, n ≤ j+l → P.cell j m ∈ V j →
      ∃ k ≥ j, P.cell k m ∈ R.stops k from hs n j (by omega) hj
  intro l
  induction l with
  | zero =>
    intro j h hj
    rw [hn j (by omega)] at hj
    exact (notMem_empty _ hj).elim
  | succ l ih =>
    intro j h hj
    by_cases ht : P.cell j m ∈ R.stops j
    · exact ⟨j,le_rfl,ht⟩
    have hp := (C.support j _ hj ht).1
    rw [← P.inherit_cell] at hp
    obtain ⟨k,hk,hv⟩ := ih (j+1) (by omega) hp
    exact ⟨k,by omega,hv⟩

theorem outside (j : ℕ) (i : X) (hi : i ∈ V j) (hs : i ∉ R.stops j)
    (m : M) (hm : P.cell j m = i) (e : M) (he : P.birth e < j) (hr : e ∉ P.event) :
    C.scale j ≤ dist (P.pos e) (P.pos m) := by
  obtain ⟨hp,hc⟩ := C.support j i hi hs
  have hx : P.cell (j+1) e ≠ R.parent j i := by
    intro heq
    rw [← heq] at hp
    obtain ⟨k,hk,ht⟩ := C.reaches e _ hp
    have := P.antichain e _ _ (P.root e hr) ht
    omega
  have hs' := C.spacing (j+1) _ _ hx
  have h₁ := C.inside j m
  have h₂ := C.inside (j+1) e
  rw [hm] at h₁
  rw [dist_comm] at h₂
  have h₃ := dist_triangle ((C.grid (j+1)).center (P.cell (j+1) e)) (P.pos e)
    ((C.grid (j+1)).center (R.parent j i))
  have h₄ := dist_triangle (P.pos e) (P.pos m) ((C.grid (j+1)).center (R.parent j i))
  have h₅ := dist_triangle (P.pos m) ((C.grid j).center i)
    ((C.grid (j+1)).center (R.parent j i))
  linarith only [hc,hs',h₁,h₂,h₃,h₄,h₅]

include C in
theorem count
    (ha : ∀ j, (P.layer j).card ≤ L * a j)
    (hc : ∀ j, Attached (P.contacts j (L*C.scale j)) (P.starts j (L*C.scale j)) (P.layer j))
    (n : ℕ) :
    ∑ j ∈ range n, (R.old j ∩ V j).card ≤ (D*L^2 + L) * ∑ j ∈ range n, a j := by
  obtain ⟨F,H,hh,hp,he,hb,hl⟩ := P.forest (l := fun j => L*C.scale j) hc
  have hd (j) : (F.present j).card ≤ L * a j := by
    rw [Forest.present,he,hb]
    exact ha j
  let A : Length F a L := ⟨C.scale,C.positive,C.grows,hd,hl⟩
  have hm : Nonempty (Margin H A V D) := by
    refine ⟨⟨C.grid,C.size,fun j i hi => C.covers _ _ (mem_inter.mp (mem_sdiff.mp hi).1).2,
      ?_,?_⟩⟩
    · intro j i _ m h
      rw [hh] at h
      rw [hp,← h]
      exact (add_le_add le_rfl (C.inside j m)).trans (C.thick j)
    intro j i hi m h
    rw [hh] at h
    rw [hp,hb,he]
    exact C.outside j i (mem_inter.mp (mem_sdiff.mp hi).1).2 (mem_sdiff.mp hi).2 m h
  exact hm.some.count n

end Cubes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
