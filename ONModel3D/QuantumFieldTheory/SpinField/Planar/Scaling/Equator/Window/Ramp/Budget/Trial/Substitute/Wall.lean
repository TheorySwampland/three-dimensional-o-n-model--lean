module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut

/-! Separation of a mixed magnetic history by an exact wall. Only
the multispin windows require a side condition in addition to coverage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open Magnetic (Entry Inside old localH)
open UniqueCFT.Entropy LayerBridge.Surface

variable {V Q : Finset Site} {F G B : Finset Entry}

/-- A channel in the previous history can be generated on one
of the two sides, without reading spins on the other side. -/
def Separated (U V : Finset Site) (D : Finset Entry) : Prop :=
  ∀ i ∈ D, Magnetic.support i ⊆ V ∨ Magnetic.support i ⊆ U \ V

private theorem through (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : Disjoint P V) (hf : Inside V F) (hg : Inside V G) :
    cmi (localH ν X U) (old (truth P)) (B ∪ F) G ≤
      cmi (localH ν X U) (old (truth P)) B (old (truth V)) := by
  have hs : Disjoint (old (truth P)) F := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact disjoint_left.mp hp hx (hf _ hj (mem_singleton_self _))
  apply process (Magnetic.submodular hν X) (Magnetic.old_disjoint (truth_disjoint hp)) hs
  apply Magnetic.private_channels hν
  intro i hi x hx
  have hv := (hf.union hg) i hi hx
  exact mem_toLeft.mpr (mem_toLeft.mpr (mem_union_right _
    (Magnetic.mem_old.mpr ((mem_truth _ _).mpr hv))))

/-- Once the exact separating wall is revealed, the mixed history
severs the terminal from every internal channel, including a trial
magnetic answer. -/
theorem Separated.cut (s : Separated U V B) (hν : InRegion betaChi U ν) (X : ℝ)
    (hv : V ⊆ U) (hz : Z ⊆ U) (hn : neighborhood V ⊆ Z ∪ V)
    (hp : P ⊆ U) (hd : Disjoint P V) (hg : Inside V G) :
    cmi (localH ν X U) (old (truth P)) (old (truth Z) ∪ B) G = 0 := by
  let I := B.filter fun i => Magnetic.support i ⊆ V
  let O := B \ I
  have hi : Inside V I := fun _ he => (mem_filter.mp he).2
  have ho : Inside (U \ V) O := by
    intro i he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    exact (s i h₁).resolve_left fun h₃ => h₂ (mem_filter.mpr ⟨h₁,h₃⟩)
  have hq : Inside (U \ V) (old (truth P)) :=
    Magnetic.inside_truth.mpr (subset_sdiff.mpr ⟨hp,hd⟩)
  have hw := (hν U (Subset.refl _)).window
  apply le_antisymm
  · rw [show B = O ∪ I from (sdiff_union_of_subset (filter_subset _ B)).symm, ← union_assoc]
    apply (through hw X hd hi hg).trans
    rw [cmi_symm]
    apply (through hw X disjoint_sdiff ho hq).trans
    rw [Magnetic.local_cmi_old]
    exact (Shell.cut hν X hv hz sdiff_subset disjoint_sdiff hn).le
  apply (Magnetic.submodular hw X).cmi_nonneg_of_disjoint
  refine disjoint_left.mpr fun i h₁ h₂ => ?_
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h₁
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  exact disjoint_left.mp hd hx (hg _ h₂ (mem_singleton_self _))

/-- Single-site labels lie on a definite side automatically. Only old
magnetic windows need a separate geometric check. -/
theorem separated_record (hl : L ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ V ∨ j.2.1 ⊆ U \ V) :
    Separated U V (Magnetic.labels (White.labels L D) A) := by
  have hs (x : Site) (hx : x ∈ U) : ({x} : Finset Site) ⊆ V ∨ {x} ⊆ U \ V := by
    by_cases h : x ∈ V
    · exact .inl (singleton_subset_iff.mpr h)
    exact .inr (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx,h⟩))
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨l,hj,rfl⟩ := mem_image.mp hi
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact hs x (hl hx)
    obtain ⟨j,hk,rfl⟩ := mem_image.mp hj
    exact hs j.1 (hd _ hk)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ha j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
