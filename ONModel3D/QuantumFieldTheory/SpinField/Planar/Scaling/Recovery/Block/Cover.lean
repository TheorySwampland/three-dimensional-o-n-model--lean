module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Frame

/-! An integer rectangle admits uniformly bounded covers of both separating
surfaces. The enlarged covering cubes stay in the respective safe regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {e : Site × Site} {r k n M L : ℕ}

theorem inner (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r) :
    ∃ T : Finset Site, T.card ≤ count M L ∧
      (neighborhood (rect (erode e k)) \ rect (erode e k) ⊆
        T.biUnion fun c => move c (box r)) ∧
      (∀ c ∈ T, move c (box (2*r)) ⊆ rect (erode e (k/2))) ∧ bounded T r := by
  refine select (o := e.1) ?_ hl (fun _ hx _ hy =>
    inner_room hr hk (Finset.mem_sdiff.mp hx).1 hy)
  intro x hx
  refine extent h hn (by omega) fun i => ?_
  have := margin (Finset.mem_sdiff.mp hx).1 i
  simp only [erode] at this
  omega

theorem outer (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r) :
    ∃ T : Finset Site, T.card ≤ count M L ∧
      (neighborhood (rect (inflate e k)) \ rect (inflate e k) ⊆
        T.biUnion fun c => move c (box r)) ∧
      (∀ c ∈ T, move c (box (2*r)) ⊆
        rect (inflate e (2*k)) \ rect (inflate e (k/2))) ∧ bounded T r := by
  refine select (o := e.1) ?_ hl (fun _ hx _ hy => outer_room hr hk hx hy)
  intro x hx
  exact extent h hn (by omega) (margin (Finset.mem_sdiff.mp hx).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover
end
