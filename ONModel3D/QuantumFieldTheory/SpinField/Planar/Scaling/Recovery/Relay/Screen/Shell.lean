module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Geometry

/-! An outer rectangular shell supplies the hypotheses for screening.
Its doubled cubes fit between the half-width and double-width walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open Finset StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open Recovery.Block
open Recovery.Block.Screen (region Separates)

variable {A B E : Finset Site} {e : Site × Site} {r k n M L : ℕ}

private theorem inflate_mono {a b : ℕ} (h : a ≤ b) :
    rect (inflate e a) ⊆ rect (inflate e b) := by
  intro x hx
  apply mem_rect.mpr
  intro i
  have hi := mem_rect.mp hx i
  simp only [inflate] at hi ⊢
  omega

theorem outer_with_base (plane : Site × Site) (h : Size e n M) (hr : 1 ≤ r)
    (hk : 100*r ≤ k) (hn : k ≤ n) (hl : n ≤ L*r)
    (ha : A ⊆ rect (inflate e (k/2))) (hb : Disjoint (rect (inflate e (2*k))) B)
    (he : Disjoint (rect (inflate e (2*k)) \ rect (inflate e (k/2))) E) :
    ∃ T : Finset Site, T.card ≤ Cover.count M L ∧ Separates T r A B (rect (inflate e k)) ∧
      region T (2*r) ⊆ rect (inflate e (2*k)) \ rect (inflate e (k/2)) ∧
      Rectangular T r (rect plane \ E) := by
  let D := rect (inflate e k)
  let V := rect (inflate e (2*k)) \ rect (inflate e (k/2))
  let P := neighborhood D \ D
  let T := Cover.grid e.1 r P
  have hP : P ⊆ move e.1 (box ((M+2)*n)) := by
    intro x hx
    exact Cover.extent h hn (by omega) (Cover.margin (mem_sdiff.mp hx).1)
  have hV : ∀ x ∈ P, move x (box (3*r)) ⊆ V :=
    fun _ hx _ hy => Cover.outer_room hr hk hx hy
  have hsub : region T (2*r) ⊆ V := by
    intro x hx
    obtain ⟨c,hc,hx'⟩ := mem_biUnion.mp hx
    exact Cover.grid_inside e.1 hV c hc hx'
  have hD : A ⊆ D ∧ Disjoint D B :=
    ⟨ha.trans (inflate_mono (by omega)),hb.mono_left (inflate_mono (by omega))⟩
  refine ⟨T,Cover.grid_card hP hl,⟨Cover.grid_cover e.1 r P,?_,.inl hD⟩,hsub,?_⟩
  · exact hb.mono_left (hsub.trans sdiff_subset)
  simpa only [union_empty] using
    (plane_rectangular (A := E) (B := ∅) plane (by simpa only [union_empty] using he.mono_left hsub))

theorem outer (plane : Site × Site) (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r)
    (ha : A ⊆ rect (inflate e (k/2))) (hb : Disjoint (rect (inflate e (2*k))) B) :
    ∃ T : Finset Site, T.card ≤ Cover.count M L ∧ Separates T r A B (rect (inflate e k)) ∧
      region T (2*r) ⊆ rect (inflate e (2*k)) \ rect (inflate e (k/2)) ∧
      Rectangular T r (rect plane \ (A ∪ B)) := by
  refine outer_with_base plane h hr hk hn hl ha hb (disjoint_union_right.mpr ⟨?_,?_⟩)
  · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (ha hy)
  exact hb.mono_left sdiff_subset

/-- Use one grid radius and one true plane record for both shells. -/
theorem nested (plane : Site × Site) (h : Size e n M) (hr : 1 ≤ r)
    {K : ℕ} (hk : 100*r ≤ k) (hkK : 4*k ≤ K) (hK : K ≤ n) (hl : n ≤ L*r)
    (ha : A ⊆ rect (inflate e (k/2))) (hb : Disjoint (rect (inflate e (2*K))) B) :
    ∃ T U : Finset Site, T.card ≤ Cover.count M L ∧ U.card ≤ Cover.count M L ∧
      Separates T r A B (rect (inflate e K)) ∧
      Separates U r A (region T (2*r)) (rect (inflate e k)) ∧
      region T (2*r) ⊆ rect (inflate e (2*K)) ∧
      region U (2*r) ⊆ rect (inflate e (2*K)) ∧
      Rectangular T r (rect plane \ (A ∪ B)) ∧
      Rectangular U r (rect plane \ (A ∪ B)) := by
  obtain ⟨T,hT,hsep,hband,hrect⟩ := outer plane h hr (by omega : 100*r ≤ K) hK hl
    (ha.trans (inflate_mono (by omega))) hb
  have hclear : Disjoint (rect (inflate e (2*k))) (region T (2*r)) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hband hy)).2 (inflate_mono (by omega) hx)
  have hinner : Disjoint (rect (inflate e (2*k)) \ rect (inflate e (k/2))) (A ∪ B) := by
    apply disjoint_union_right.mpr
    refine ⟨disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (ha hy),?_⟩
    exact hb.mono_left (sdiff_subset.trans (inflate_mono (by omega)))
  obtain ⟨U,hU,hsep',hband',hrect'⟩ :=
    outer_with_base plane h hr hk (by omega : k ≤ n) hl ha hclear hinner
  exact ⟨T,U,hT,hU,hsep,hsep',hband.trans sdiff_subset,
    hband'.trans (sdiff_subset.trans (inflate_mono (by omega))),hrect,hrect'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
