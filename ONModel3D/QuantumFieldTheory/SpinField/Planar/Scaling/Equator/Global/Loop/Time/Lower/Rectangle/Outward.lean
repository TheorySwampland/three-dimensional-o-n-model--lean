module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Shell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Shell

/-! A second wall separates the outer record from the inner report.
The same planar record is rectangular on both walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Finset StatisticalMechanics
open Recovery.Block
open Recovery.Block.Screen (region Separates)
open Recovery.Relay.Screen (Rectangular grid)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

theorem outward_shells {A B : Finset Site} {o : Site} {r k K n M L : ℕ}
    (e : Site × Site) (hc : A ⊆ move o (box (M*n)))
    (hr : 1 ≤ r) (hk : 100*r ≤ k) (hkK : 4*k ≤ K) (hK : K ≤ n) (hnL : n ≤ L*r)
    (hB : Disjoint (region A (2*K)) B) :
    ∃ T U : Finset Site, T.card ≤ Cover.count M L ∧ U.card ≤ Cover.count M L ∧
      Separates T r A B (region A k) ∧ Separates U r (region T (2*r)) B (region A K) ∧
      Disjoint (region T (2*r)) (region U (2*r)) ∧
      region T (2*r) ⊆ region A (2*K) ∧ region U (2*r) ⊆ region A (2*K) ∧
      Rectangular T r (rect e \ (A ∪ B)) ∧ Rectangular U r (rect e \ (A ∪ B)) := by
  have hn : 1 ≤ n := by omega
  have hsafe {j : ℕ} (hj : j ≤ K) : Disjoint (region A (2*j) \ region A (j/2)) (A ∪ B) :=
    disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun _ hx ha =>
      (mem_sdiff.mp hx).2 (subset_region A (j/2) ha),
      hB.mono_left (sdiff_subset.trans (region_mono (by omega)))⟩
  obtain ⟨T,hT,hs,hTb,hTr⟩ := grid (r := r) (D := region A k) e
    (wall_extent hc (by omega) hn) hnL (fun _ hx _ hy => wall_band hr hk hx hy)
    (hsafe (j := k) (by omega))
    (.inl ⟨subset_region A k,hB.mono_left (region_mono (by omega))⟩)
  obtain ⟨U,hU,hsep,hUb,hUr⟩ := grid (r := r) (D := region A K) e
    (wall_extent hc hK hn) hnL (fun _ hx _ hy => wall_band hr (by omega) hx hy)
    (hsafe (j := K) le_rfl)
    (.inl ⟨subset_region A K,hB.mono_left (region_mono (by omega))⟩)
  have hT' : region T (2*r) ⊆ region A (2*k) := hTb.trans sdiff_subset
  have hU' : region U (2*r) ⊆ region A (2*K) := hUb.trans sdiff_subset
  have hd : Disjoint (region T (2*r)) (region U (2*r)) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (hUb hy)).2 (region_mono (by omega : 2*k ≤ K/2) (hT' hx))
  have hsep' : Separates U r (region T (2*r)) B (region A K) :=
    ⟨hsep.1, hsep.2.1, .inl ⟨hT'.trans (region_mono (by omega)), hB.mono_left (region_mono (by omega))⟩⟩
  exact ⟨T,U,hT,hU,hs,hsep',hd,hT'.trans (region_mono (by omega)),hU',hTr,hUr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
