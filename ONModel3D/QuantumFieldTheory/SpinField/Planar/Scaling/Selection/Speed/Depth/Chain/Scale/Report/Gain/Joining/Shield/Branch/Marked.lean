module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Cubes

/-! Connect the occupied sites to the previous registrations on the
same mesh used for the rooted sum. A new site can be a cell center,
or any point in its cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

variable {X I M : Type} {R : Register X} {P : Placement R M}
    {S V : Finset I} {U : I → Finset X} {G : Mesh X} {j : ℕ}

def Mesh.touch (G : Mesh X) (x : X) := G.ball (G.center x)

theorem Mesh.connected (W : Finset X)
    (h : Attached (G.neighbors S U) (G.hits S U W) V)
    (hi : ∀ i ∈ V, LinkedSites G.touch (U i)) :
    Attached G.touch (G.around W) (V.biUnion U) := by
  refine h.sites hi ?_ ?_
  · intro i _ hr
    obtain ⟨x,hx,hy⟩ := (mem_filter.mp hr).2
    exact ⟨x,hy,hx⟩
  intro i _ k _ he
  obtain ⟨x,hx,hk⟩ := (mem_filter.mp he).2
  obtain ⟨y,hy,ht⟩ := mem_biUnion.mp hx
  exact ⟨x,hk,y,hy,ht⟩

namespace Placement

structure Marked (P : Placement R M) (j : ℕ) (G : Mesh X)
    (V : Finset I) (U : I → Finset X) (l : ℝ) where
  mark : X → M
  full : P.layer j = (V.biUnion U).image mark
  radial : ℝ
  short : ∀ x ∈ V.biUnion U, dist (P.pos (mark x)) (G.center x) ≤ radial
  previous : ∀ e, dist (P.pos e) (G.center (P.cell j e)) ≤ radial
  length : radial + G.radius + radial ≤ l
  connected : ∀ i ∈ V, LinkedSites G.touch (U i)

namespace Marked

variable {l : ℝ} (T : Marked P j G V U l)

include T in
theorem card {m : I → ℕ} (h : ∀ i ∈ V, (U i).card ≤ m i) :
    (P.layer j).card ≤ ∑ i ∈ V, m i := by
  rw [T.full]
  exact card_image_le.trans (card_biUnion_le.trans (sum_le_sum h))

private theorem edge {x y : X} {e : M} (hx : x ∈ V.biUnion U)
    (hy : x ∈ G.touch y) (he : dist (P.pos e) (G.center y) ≤ T.radial) :
    dist (P.pos (T.mark x)) (P.pos e) ≤ l := by
  have hd : dist (G.center x) (G.center y) ≤ G.radius := by
    rw [dist_comm]
    exact (mem_filter.mp hy).2
  rw [dist_comm] at he
  refine (dist_triangle _ (G.center y) _).trans ((add_le_add ?_ he).trans T.length)
  exact (dist_triangle _ (G.center x) _).trans (add_le_add (T.short x hx) hd)

include T in
theorem attached (h : Attached (G.neighbors S U) (G.hits S U (R.current j)) V) :
    Attached (P.contacts j l) (P.starts j l) (P.layer j) := by
  rw [T.full]
  refine (Mesh.connected _ h T.connected).map_sites T.mark ?_ ?_
  · intro x hx hr
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hr
    refine mem_filter.mpr ⟨T.full.symm ▸ mem_image_of_mem _ hx,i,hi,?_⟩
    intro e he
    subst i
    exact T.edge hx ht (T.previous e)
  intro i hi x hx ht
  exact mem_filter.mpr ⟨T.full.symm ▸ mem_image_of_mem _ hx,T.edge hx ht (T.short i hi)⟩

end Marked

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
