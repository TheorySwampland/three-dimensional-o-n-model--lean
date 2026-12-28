module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Curtain

/-! The retained prefix has one Gaussian reading per site, even
after the current panel is put back. Only sites in the interrupted
part of that panel are charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Substitute
open Bridge (tags Limited tags_limited)

variable {U W T : Finset Site} {Y₀ Y : Panel} {Z : ℝ} {j : White.Tag}

def interrupted (Y : Panel) (T : Finset Site) : Panel :=
  ⟨Y.support ∩ T,Y.weight⟩

theorem site (h : j ∈ tags Y) : j.1 ∈ Y.support := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact hx

theorem kept (hy : Disjoint Y₀.support W) (ht : T ⊆ W) (Y : Panel) :
    tags Y₀ ⊆ remain Y₀ Y T :=
  fun _ hj => mem_filter.mpr ⟨mem_union_left _ hj,fun h => disjoint_left.mp hy (site hj) (ht h)⟩

theorem restore (hy : Disjoint Y₀.support W) (ht : T ⊆ W) (Y : Panel) :
    remain Y₀ Y T ∪ tags (interrupted Y T) = tags Y₀ ∪ tags Y := by
  apply Subset.antisymm (union_subset (filter_subset _ _) (Subset.trans
    (image_mono (fun x => (x,Y.weight x)) inter_subset_left) subset_union_right))
  refine union_subset ((kept hy ht Y).trans subset_union_left) ?_
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  by_cases hx' : x ∈ T
  · exact mem_union_right _ (mem_image_of_mem (fun z => (z,Y.weight z))
      (mem_inter.mpr ⟨hx,hx'⟩))
  exact mem_union_left _ (mem_filter.mpr
    ⟨mem_union_right _ (mem_image_of_mem (fun z => (z,Y.weight z)) hx),hx'⟩)

theorem limited (hz : 0 ≤ Z) (h₀ : Y₀.Fits U Z) (h₁ : Y.Fits W Z)
    (hy : Disjoint Y₀.support W) : Limited (tags Y₀ ∪ tags Y) Z := by
  have hL := tags_limited hz h₀
  have hR := tags_limited hz h₁
  refine ⟨fun j hj => (mem_union.mp hj).elim (hL.1 j) (hR.1 j), fun x => ?_⟩
  rw [filter_union]
  have he (Q : Panel) (hx : x ∉ Q.support) : (tags Q).filter (fun j => j.1 = x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨ht,hx'⟩ := mem_filter.mp hj
    exact hx (hx' ▸ site ht)
  by_cases hx : x ∈ Y₀.support
  · rw [he Y (fun h => disjoint_left.mp hy hx (h₁.1 h)),union_empty]
    exact hL.2 x
  rw [he Y₀ hx,empty_union]
  exact hR.2 x

theorem retained_inside (hw : W ⊆ U) (h₀ : Y₀.Fits U Z) (h₁ : Y.Fits W Z) (T : Finset Site) :
    ∀ j ∈ remain Y₀ Y T, j.1 ∈ U := by
  intro j hj
  rcases mem_union.mp (mem_filter.mp hj).1 with h | h
  · exact h₀.1 (site h)
  exact hw (h₁.1 (site h))

theorem interrupted_fits (hw : W ⊆ U) (hy : Y.Fits W Z) (T : Finset Site) :
    (interrupted Y T).Fits U Z :=
  ⟨inter_subset_left.trans (hy.1.trans hw),fun x hx => hy.2 x (mem_inter.mp hx).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore
end
