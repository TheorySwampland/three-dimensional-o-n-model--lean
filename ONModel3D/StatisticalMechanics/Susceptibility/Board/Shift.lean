module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Reflect

/-! Translate a patch without changing its conditional angular reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board

open Finset MeasureTheory Filter PhaseDiagram
open FixedCenter.Large
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {k r R : ℕ}

def shift (t : DyadicTorus k) (P : Piece k R) : Piece k R where
  sites := P.sites.image (Equiv.addLeft t)
  x := t + P.x
  y := t + P.y
  hx := mem_image_of_mem _ P.hx
  hy := mem_image_of_mem _ P.hy
  height z := P.height (-t + z)
  step e hx hy := by
    let b : Arc k := (-t + e.1,e.2)
    have hv : tip b = -t + tip e := by rw [tip_eq,tip_eq]; exact add_assoc _ _ _
    have hm (z : DyadicTorus k) (h : z ∈ P.sites.image (Equiv.addLeft t)) :
        -t + z ∈ P.sites := by
      rcases mem_image.mp h with ⟨x,hx,rfl⟩
      simpa only [Equiv.coe_addLeft,neg_add_cancel_left] using hx
    have h : tip b ∈ P.sites := hv.symm ▸ hm _ hy
    change P.height (-t + tip e) - P.height (-t + e.1) = _
    rw [← hv]
    exact P.step b (hm _ hx) h
  rise := by simpa only [neg_add_cancel_left] using P.rise

theorem mem_shift (t : DyadicTorus k) (P : Piece k R) (z : DyadicTorus k) :
    z ∈ (shift t P).sites ↔ ∃ x ∈ P.sites, t+x=z := mem_image

theorem value_shift (β : ℝ) (i j : Fin N) (t : DyadicTorus k) (P : Piece k R)
    (σ : DyadicTorus k → Spin N) :
    value β i j (shift t P) σ = value β i j P (fun x => σ (t+x)) := by
  let ρ := Equiv.addLeft t
  let τ := Equiv.prodCongr ρ (Equiv.refl (Fin 3))
  have he : Relabel Prod.fst (tip (k := k)) ρ τ := by
    intro e
    refine Or.inl ⟨rfl,?_⟩
    rw [tip_eq,tip_eq]
    exact add_assoc _ _ _
  exact polar_reindex ρ τ he β i j P.sites P.x P.y σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board
end
