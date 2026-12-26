module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Shift

/-! Reflect a patch, reversing the height if the mirror is normal to time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board

open Finset MeasureTheory Filter PhaseDiagram
open FixedCenter.Large
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {k r R : ℕ}

open StatMech.FrontierA

theorem mirror_step (d : Fin 3) (P : Piece k R) (e : Arc k)
    (hx : flipVertex d e.1 ∈ P.sites) (hy : flipVertex d (tip e) ∈ P.sites) :
    (if d = 0 then -P.height (flipVertex d (tip e)) else P.height (flipVertex d (tip e))) -
    (if d = 0 then -P.height (flipVertex d e.1) else P.height (flipVertex d e.1)) =
      uniform e := by
  have h : (flipEdge d e).1 ∈ P.sites ∧ tip (flipEdge d e) ∈ P.sites := by
    by_cases ha : e.2 = d
    · rwa [(flip_same d e ha).1,(flip_same d e ha).2,and_iff_left hx]
    rwa [(flip_other d e ha).1,(flip_other d e ha).2,and_iff_left hy]
  have he : P.height (tip (flipEdge d e)) - P.height (flipEdge d e).1 = uniform e :=
    P.step _ h.1 h.2
  by_cases ha : e.2 = d
  · rw [(flip_same d e ha).1,(flip_same d e ha).2] at he
    by_cases hd : d = 0
    · rw [ite_eq_left hd,ite_eq_left hd,neg_sub_neg]
      exact he
    rw [ite_eq_right hd,ite_eq_right hd]
    simp only [uniform,ha,hd,ite_false] at he ⊢
    linarith only [he]
  rw [(flip_other d e ha).1,(flip_other d e ha).2] at he
  by_cases hd : d = 0
  · rw [ite_eq_left hd,ite_eq_left hd,neg_sub_neg]
    have h0 : e.2 ≠ 0 := hd ▸ ha
    simp only [uniform,h0,ite_false] at he ⊢
    linarith only [he]
  rwa [ite_eq_right hd,ite_eq_right hd]

def mirror (d : Fin 3) (P : Piece k R) : Piece k R where
  sites := P.sites.image (flipVertex d)
  x := flipVertex d P.x
  y := flipVertex d P.y
  hx := mem_image_of_mem _ P.hx
  hy := mem_image_of_mem _ P.hy
  height x := if d = 0 then -P.height (flipVertex d x) else P.height (flipVertex d x)
  step e hx hy := by
    have hm (z : DyadicTorus k) (h : z ∈ P.sites.image (flipVertex d)) :
        flipVertex d z ∈ P.sites := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rwa [flip_flip]
    exact mirror_step d P e (hm _ hx) (hm _ hy)
  rise := by
    simp only [flip_flip]
    split
    · rw [neg_sub_neg,abs_sub_comm]
      exact P.rise
    exact P.rise

theorem mem_mirror (d : Fin 3) (P : Piece k R) (z : DyadicTorus k) :
    z ∈ (mirror d P).sites ↔ ∃ x ∈ P.sites, isingTorusReflectSite d x=z := mem_image

theorem value_mirror (β : ℝ) (i j : Fin N) (d : Fin 3) (P : Piece k R)
    (σ : DyadicTorus k → Spin N) :
    value β i j (mirror d P) σ = value β i j P (fun x => σ (isingTorusReflectSite d x)) :=
  polar_reindex _ _ (relabel_mirror d) β i j P.sites P.x P.y σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board
end
