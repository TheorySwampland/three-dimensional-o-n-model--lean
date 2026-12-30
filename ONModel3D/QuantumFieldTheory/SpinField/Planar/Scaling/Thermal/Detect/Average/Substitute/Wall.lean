module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut

/-! Separation of a mixed magnetic history by an exact wall, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open Magnetic (Entry Inside old localH)
open UniqueCFT.Entropy LayerBridge.Surface

variable {V Q : Finset Site} {F G B : Finset Magnetic.Entry}

private theorem through (hν : ResamplesWindow β U ν) (X : ℝ)
    (hp : Disjoint P V) (hf : Magnetic.Inside V F) (hg : Magnetic.Inside V G) :
    cmi (Magnetic.localH ν X U) (Magnetic.old (truth P)) (B ∪ F) G ≤
      cmi (Magnetic.localH ν X U) (Magnetic.old (truth P)) B (Magnetic.old (truth V)) := by
  have hs : Disjoint (Magnetic.old (truth P)) F := by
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
theorem Separated.cut (s : Separated U V B) (hν : InRegion β U ν) (X : ℝ)
    (hv : V ⊆ U) (hz : Z ⊆ U) (hn : neighborhood V ⊆ Z ∪ V)
    (hp : P ⊆ U) (hd : Disjoint P V) (hg : Magnetic.Inside V G) :
    cmi (Magnetic.localH ν X U) (Magnetic.old (truth P)) (Magnetic.old (truth Z) ∪ B) G = 0 := by
  let I := B.filter fun i => Magnetic.support i ⊆ V
  let O := B \ I
  have hi : Magnetic.Inside V I := fun _ he => (mem_filter.mp he).2
  have ho : Magnetic.Inside (U \ V) O := by
    intro i he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    exact (s i h₁).resolve_left fun h₃ => h₂ (mem_filter.mpr ⟨h₁,h₃⟩)
  have hq : Magnetic.Inside (U \ V) (Magnetic.old (truth P)) :=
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

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open LayerBridge.Surface UniqueCFT.Entropy
open Magnetic (Entry Inside old fresh labels)

namespace Screen
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Screen

variable (s : Screen U P Z A)

theorem zero (hν : InRegion β U ν) (X : ℝ) (hl : L ⊆ U) (hp : P ⊆ U)
    (hd : ∀ i ∈ D, i.1 ∈ U)
    {F : Finset Magnetic.Entry} (hf : Magnetic.Inside s.V F) :
    cmi (Magnetic.H ν X) (Magnetic.old (truth P)) (Magnetic.labels (White.labels (L ∪ Z) D) A) F = 0 := by
  have ha (j) (hj : j ∈ A) : j.2.1 ⊆ U :=
    (s.split j hj).elim (fun h => h.trans s.cover) fun h => h.trans sdiff_subset
  have hi : Magnetic.Inside U F := fun i h => (hf i h).trans s.cover
  rw [← Magnetic.local_cmi ν X (Magnetic.inside_truth.mpr hp)
    (Magnetic.inside_record (union_subset hl s.wall) hd ha) hi, ← Magnetic.truth_record]
  exact (Separated.cut (separated_record hl hd s.split)) hν X s.cover s.wall s.boundary hp s.outside hf

/-- A comparison proved for the exact inner wall also applies to any
current observation generated inside it, with the same two output weights. -/
theorem inside (hν : InRegion β U ν) (hl : L ⊆ U) (hp : P ⊆ U)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ho : Disjoint P Z) {F B Y : Finset Magnetic.Entry}
    (hf : Magnetic.Inside s.V F) {a e : ℝ}
    (h : Comparison (Magnetic.H ν X) (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
      (Magnetic.old (truth Z)) B Y a e) :
    Comparison (Magnetic.H ν X) (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
      F B Y a e := by
  have ha (j) (hj : j ∈ A) : j.2.1 ⊆ U :=
    (s.split j hj).elim (fun h => h.trans s.cover) fun h => h.trans sdiff_subset
  have hP := Magnetic.inside_truth.mpr hp
  have hD := Magnetic.inside_record hl hd ha
  have hZ := Magnetic.inside_truth.mpr s.wall
  have hF : Magnetic.Inside U F := fun i hi => (hf i hi).trans s.cover
  have he := reveal (Magnetic.submodular (hν U (Subset.refl _)).window X)
    (Magnetic.old_disjoint (truth_disjoint ho)) F (Magnetic.labels (White.labels L D) A)
  rw [Magnetic.local_cmi ν X hP hD hF, Magnetic.local_cmi ν X hP hD hZ,
    Magnetic.local_cmi ν X hP (hD.union hZ) hF, union_comm _ (Magnetic.old (truth Z)),
    Magnetic.truth_record, (Screen.zero s) hν X hl hp hd hf, add_zero] at he
  exact he.trans h

end Screen

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
