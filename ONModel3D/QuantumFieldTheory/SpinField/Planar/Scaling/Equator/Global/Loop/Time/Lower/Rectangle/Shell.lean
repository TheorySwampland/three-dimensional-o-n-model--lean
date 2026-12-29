module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Geometry

/-! The two separating walls use thickenings of the actual lattice
patch. This permits windows in a rotating frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Finset StatisticalMechanics PhaseDiagram.Pressure
open Recovery.Block
open Recovery.Block.Screen (region Separates)
open Recovery.Relay.Screen (Rectangular grid)

variable {A B : Finset Site} {o : Site} {r k K n M L : ℕ}

private theorem self_cube (x : Site) (k : ℕ) : x ∈ move x (box k) :=
  Cover.mem_cube.mpr fun i => by omega

theorem subset_region (A : Finset Site) (k : ℕ) : A ⊆ region A k :=
  fun x hx => mem_biUnion.mpr ⟨x,hx,self_cube x k⟩

theorem region_mono (h : k ≤ K) : region A k ⊆ region A K := by
  intro x hx
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨a,ha,Cover.add h (self_cube x 0) (by omega)⟩

private theorem near_wall {D : Finset Site} {x : Site} (h : x ∈ neighborhood D) :
    ∃ y ∈ D, x ∈ move y (box 1) := by
  rcases mem_union.mp h with hx | hx
  · exact ⟨x,hx,self_cube x 1⟩
  obtain ⟨z,hz,he⟩ : ∃ z ∈ incidentBonds D, x = z.1 ∨ x = target z := by
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact ⟨z,hz,.inl rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨z,hz,.inr rfl⟩
  have hstep : target z ∈ move z.1 (box 1) := by
    apply Cover.mem_cube.mpr
    intro i
    by_cases h : i = z.2
    · simp [target,h]
      omega
    · simp [target,h]
  rcases mem_incident.mp hz with hz' | hz' <;> rcases he with rfl | rfl
  · exact ⟨_,hz',self_cube _ _⟩
  · exact ⟨_,hz',hstep⟩
  · exact ⟨_,hz',Cover.reverse hstep⟩
  · exact ⟨_,hz',self_cube _ _⟩

private theorem wall_band (hr : 1 ≤ r) (hk : 100*r ≤ k) {x y : Site}
    (hx : x ∈ neighborhood (region A k) \ region A k) (hy : y ∈ move x (box (3*r))) :
    y ∈ region A (2*k) \ region A (k/2) := by
  obtain ⟨hx',hx⟩ := mem_sdiff.mp hx
  obtain ⟨p,hp,hpx⟩ := near_wall hx'
  obtain ⟨a,ha,hap⟩ := mem_biUnion.mp hp
  have hxy : y ∈ move p (box (1+3*r)) := Cover.add hpx hy le_rfl
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,ha,Cover.add hap hxy (by omega)⟩,?_⟩
  intro h
  obtain ⟨b,hb,hby⟩ := mem_biUnion.mp h
  exact hx (mem_biUnion.mpr ⟨b,hb,Cover.add hby (Cover.reverse hy) (by omega)⟩)

private theorem wall_extent (hc : A ⊆ move o (box (M*n))) (hkn : k ≤ n) (hn : 1 ≤ n) :
    neighborhood (region A k) \ region A k ⊆ move o (box ((M+2)*n)) := by
  intro x hx
  obtain ⟨p,hp,hpx⟩ := near_wall (mem_sdiff.mp hx).1
  obtain ⟨a,ha,hap⟩ := mem_biUnion.mp hp
  have hax : x ∈ move a (box (k+1)) := Cover.add hap hpx le_rfl
  exact Cover.add (hc ha) hax (by rw [Nat.add_mul]; omega)

theorem screen_shells (e : Site × Site) (hc : A ⊆ move o (box (M*n)))
    (hr : 1 ≤ r) (hk : 100*r ≤ k) (hkK : 4*k ≤ K) (hK : K ≤ n) (hnL : n ≤ L*r)
    (hB : Disjoint (region A (2*K)) B) :
    ∃ T U : Finset Site, T.card ≤ Cover.count M L ∧ U.card ≤ Cover.count M L ∧
      Separates T r A B (region A K) ∧ Separates U r A (region T (2*r)) (region A k) ∧
      region T (2*r) ⊆ region A (2*K) ∧ region U (2*r) ⊆ region A (2*K) ∧
      Rectangular T r (Stress.Fixed.Construction.Displacement.Report.Layer.rect e \ (A ∪ B)) ∧
      Rectangular U r (Stress.Fixed.Construction.Displacement.Report.Layer.rect e \ (A ∪ B)) := by
  have hn : 1 ≤ n := by omega
  have hsafe {j : ℕ} (hj : j ≤ K) : Disjoint (region A (2*j) \ region A (j/2)) (A ∪ B) :=
    disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun _ hx ha =>
      (mem_sdiff.mp hx).2 (subset_region A (j/2) ha),
      hB.mono_left (sdiff_subset.trans (region_mono (by omega)))⟩
  obtain ⟨T,hT,hs,hT',hR⟩ := grid (r := r) (D := region A K) e
    (wall_extent hc hK hn) hnL (fun _ hx _ hy => wall_band hr (by omega) hx hy)
    (hsafe (j := K) le_rfl)
    (.inl ⟨subset_region A K,hB.mono_left (region_mono (by omega))⟩)
  obtain ⟨U,hU,hs',hU',hR'⟩ := grid (r := r) (D := region A k) e
    (wall_extent hc (by omega) hn) hnL (fun _ hx _ hy => wall_band hr hk hx hy)
    (hsafe (j := k) (by omega))
    (.inl ⟨subset_region A k,hB.mono_left (region_mono (by omega))⟩)
  have hsep : Disjoint (region A (2*k)) (region T (2*r)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp (hT' hx')).2 (region_mono (by omega : 2*k ≤ K/2) hx)
  exact ⟨T,U,hT,hU,hs,⟨hs'.1,hsep.mono_left (hU'.trans sdiff_subset),
    .inl ⟨subset_region A k,hsep.mono_left (region_mono (by omega))⟩⟩,
    hT'.trans sdiff_subset,hU'.trans (sdiff_subset.trans (region_mono (by omega))),hR,hR'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
