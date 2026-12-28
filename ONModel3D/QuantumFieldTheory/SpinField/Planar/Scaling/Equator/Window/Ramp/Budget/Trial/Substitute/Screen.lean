module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Cost

/-! An exact wall screens true and magnetic observations in its
interior even when the conditioning history contains both sorts of
observations. -/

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

open LayerBridge.Surface UniqueCFT.Entropy
open Magnetic (Entry Inside old fresh labels)

/-- Exact wall geometry for the current step. Every old magnetic
window stays entirely on one side. -/
structure Screen (U P Z : Finset Site) (A : Finset Tag) where
  V : Finset Site
  cover : V ⊆ U
  wall : Z ⊆ U
  boundary : neighborhood V ⊆ Z ∪ V
  outside : Disjoint P V
  split : ∀ j ∈ A, j.2.1 ⊆ V ∨ j.2.1 ⊆ U \ V

namespace Screen

variable (s : Screen U P Z A)

theorem zero (hν : InRegion betaChi U ν) (X : ℝ) (hl : L ⊆ U) (hp : P ⊆ U)
    (hd : ∀ i ∈ D, i.1 ∈ U)
    {F : Finset Entry} (hf : Inside s.V F) :
    cmi (Magnetic.H ν X) (old (truth P)) (labels (White.labels (L ∪ Z) D) A) F = 0 := by
  have ha (j) (hj : j ∈ A) : j.2.1 ⊆ U :=
    (s.split j hj).elim (fun h => h.trans s.cover) fun h => h.trans sdiff_subset
  have hi : Inside U F := fun i h => (hf i h).trans s.cover
  rw [← Magnetic.local_cmi ν X (Magnetic.inside_truth.mpr hp)
    (Magnetic.inside_record (union_subset hl s.wall) hd ha) hi, ← Magnetic.truth_record]
  exact (separated_record hl hd s.split).cut hν X s.cover s.wall s.boundary hp s.outside hf

/-- A comparison proved for the exact inner wall also applies to any
current observation generated inside it, with the same two output weights. -/
theorem inside (hν : InRegion betaChi U ν) (hl : L ⊆ U) (hp : P ⊆ U)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ho : Disjoint P Z) {F B Y : Finset Entry}
    (hf : Inside s.V F) {a e : ℝ}
    (h : Comparison (Magnetic.H ν X) (old (truth P)) (labels (White.labels L D) A)
      (old (truth Z)) B Y a e) :
    Comparison (Magnetic.H ν X) (old (truth P)) (labels (White.labels L D) A)
      F B Y a e := by
  have ha (j) (hj : j ∈ A) : j.2.1 ⊆ U :=
    (s.split j hj).elim (fun h => h.trans s.cover) fun h => h.trans sdiff_subset
  have hP := Magnetic.inside_truth.mpr hp
  have hD := Magnetic.inside_record hl hd ha
  have hZ := Magnetic.inside_truth.mpr s.wall
  have hF : Inside U F := fun i hi => (hf i hi).trans s.cover
  have he := reveal (Magnetic.submodular (hν U (Subset.refl _)).window X)
    (Magnetic.old_disjoint (truth_disjoint ho)) F (labels (White.labels L D) A)
  rw [Magnetic.local_cmi ν X hP hD hF, Magnetic.local_cmi ν X hP hD hZ,
    Magnetic.local_cmi ν X hP (hD.union hZ) hF, union_comm _ (old (truth Z)),
    Magnetic.truth_record, s.zero hν X hl hp hd hf, add_zero] at he
  exact he.trans h

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
