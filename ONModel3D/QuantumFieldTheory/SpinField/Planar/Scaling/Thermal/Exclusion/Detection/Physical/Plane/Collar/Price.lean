module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! A fixed physical gap gives a uniform bound for true angular
information on arbitrary subsets of a bounded region. First enlarge
one side to a rectangular cover, revealing each tile only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Equator.Window.Ramp.Channel (State)
open Recovery.Block.Cover (count grid)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect cmi)
open Recovery.Block
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (cover_bound)

variable {ν : State} {A D B : Finset Site} {r M : ℕ}

theorem price_nonneg (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint B A) :
    0 ≤ cmi ν ∅ B A := by
  let T := Equator.Window.Ramp.White.table hν 1
  rw [← T.exact_cost]
  exact T.ssa.cmi_nonneg_of_disjoint (Equator.Window.Ramp.truth_disjoint hd)

theorem price_mono (hν : IsFreeBoundaryState betaChi ν) (h : A ⊆ D) (hd : Disjoint B D) :
    cmi ν ∅ B A ≤ cmi ν ∅ B D := by
  let T := Equator.Window.Ramp.White.table hν 1
  rw [← T.exact_cost,← T.exact_cost]
  exact T.ssa.cmi_mono (Finset.Subset.refl _) (Finset.image_subset_image h)
    (Equator.Window.Ramp.truth_disjoint hd)

private theorem tile (h : A ⊆ move 0 (box ((M+2)*r)))
    (hd : ∀ x ∈ A, Disjoint B (move x (box (3*r)))) :
    ∃ I : Finset (Site × Site), I.card ≤ count M 1 ∧ A ⊆ I.biUnion rect ∧
      Disjoint B (I.biUnion rect) ∧
      ∀ e ∈ I, ∃ c, rect e ⊆ move c (box r) ∧ Disjoint B (move c (box (2*r))) := by
  let T := grid 0 r A
  let f := fun c => inflate (c,c) r
  have hc : T.card ≤ count M 1 := Cover.grid_card h (by omega)
  have hh (c : Site) (hc : c ∈ T) : Disjoint B (move c (box (2*r))) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    refine (hd x hx).mono_right (fun _ hy => ?_)
    exact Cover.add (Cover.reverse
      (Stress.Fixed.Construction.Mesh.Root.Block.index_mem 0 r x)) hy (by omega)
  have he : (T.image f).biUnion rect = T.biUnion (fun c => move c (box r)) := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_image,f,Cover.cube_rect]
    grind
  refine ⟨T.image f,Finset.card_image_le.trans hc,he.symm ▸ Cover.grid_cover 0 r A,?_,?_⟩
  · rw [he]
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨c,hc,hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hh c hc) hx
      (Cover.mem_cube.mpr fun i => by have := Cover.mem_cube.mp hy i; omega)
  intro e h'
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h'
  exact ⟨c,by rw [Cover.cube_rect],hh c hc⟩

theorem price (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ C : ℝ, ∀ᶠ r : ℕ in atTop, ∀ A B : Finset Site,
      A ⊆ move 0 (box ((M+2)*r)) → (∀ x ∈ A, Disjoint B (move x (box (3*r)))) →
        cmi ν ∅ B A ≤ C := by
  obtain ⟨c,hc,hs⟩ := Equator.Window.Ramp.Shell.ramp_free hν (count M 1)
  refine ⟨count M 1 * c,?_⟩
  filter_upwards [hs] with r hr A B hA hB
  obtain ⟨I,hI,hi,hd,hh⟩ := tile hA hB
  have hu := cover_bound hr B I ∅ (by simpa using hI) hd (by simp) hh
  rw [show (∅ : Finset (Site × Site)).biUnion rect = ∅ by simp] at hu
  refine (price_mono hν hi hd).trans ?_
  have he : cmi ν ∅ B (I.biUnion rect) = cmi ν ∅ (I.biUnion rect) B := by
    simp only [cmi,Finset.empty_union,Finset.union_comm B,add_comm]
  exact he.trans_le (hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) hc.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
