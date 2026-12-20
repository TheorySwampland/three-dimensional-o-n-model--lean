module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cover
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Restriction

/-! Interior cells and the positive sign comparison at retained sites,
os/vector/patch.md, lines 39, 43, 49. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {l h w : ℕ} {B D : Finset Site} {β : ℝ} {z : Site → ℝ}

theorem self_mem_cell (l : ℕ) (x : Site) : x ∈ cell l x :=
  mem_cell.mpr fun _ => by simp

namespace Cover

variable (C : Cover l h B)

theorem exists_cell {x : Site} (hx : x ∈ C.region) : ∃ u ∈ C.roots, x ∈ cell l u :=
  Finset.mem_biUnion.mp hx

theorem isolated {u : Site} (hu : u ∈ C.roots) :
    ∀ x ∈ neighborhood (cell l u), x ∈ C.region → x ∈ cell l u := by
  intro x hx hr
  obtain ⟨v, hv, hcell⟩ := C.exists_cell hr
  by_cases he : u = v
  · exact he.symm ▸ hcell
  · exact (Finset.disjoint_left.mp (C.separate u hu v hv he) hx hcell).elim

theorem close {x : Site} (hx : x ∈ C.K) : cell h x ⊆ C.region := by
  obtain ⟨u, hu, hi⟩ := C.inner x hx
  exact hi.trans (C.cell_subset hu)

theorem deep (hd : ∀ x ∈ B, cell w x ⊆ D) (hw : 2*l ≤ w) :
    ∀ y ∈ C.region, cell (w-2*l) y ⊆ D := by
  intro y hy t ht
  obtain ⟨u, hu, hcell⟩ := C.exists_cell hy
  obtain ⟨x, hx, hsub⟩ := C.outer u hu
  apply hd x hx
  refine mem_cell.mpr fun j => ?_
  have hty := mem_cell.mp ht j
  have hyx := mem_cell.mp (show y ∈ cell (2*l) x from hsub hcell) j
  omega

theorem region_subset (hd : ∀ x ∈ B, cell w x ⊆ D) (hw : 2*l ≤ w) : C.region ⊆ D :=
  fun y hy => C.deep hd hw y hy (self_mem_cell _ _)

theorem local_plus {x : Site} (hx : x ∈ C.K) (hβ : 0 ≤ β)
    (hi : ∀ t ∈ C.region, 0 ≤ z t) (hb : ∀ t, |z t| ≤ 1) :
    plus β C.region z x ≤ plus β (cell h x) z x :=
  plus_mono (C.close hx) hβ hi hb (self_mem_cell h x)

end Cover

theorem cell_plus (hβ : 0 ≤ β) (hi : ∀ t, 0 ≤ z t) (hb : ∀ t, |z t| ≤ 1)
    (x : Site) (h : ℕ) :
    plus β (cell (h+1) x) z x ≤ mean β (cell h x) z (fun b => Replacement.signAt b x) :=
  full_le_actual (neighborhood_cell_subset h x) hβ (fun t _ => hi t) hb (self_mem_cell h x)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
