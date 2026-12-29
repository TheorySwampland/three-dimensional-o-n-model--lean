module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Digit
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Read the actual finite digit records as functions of the
corresponding full angle records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Condition

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read)
open UniqueCFT.Entropy
open Plane (block layer)
open Plane.Bridge (Config)
open Prior (flat)
open Reveal (seen)

abbrev Rest (B P Q : Finset Sweep.Site) (n m : ℕ) :=
  Head B Q m × UniqueCFT.Entropy.Pattern (block m (layer n) \ (block m P ∪ block m Q))

theorem read_comap (C : Finset Sweep.Site) :
    MeasurableSpace.comap (read (N := 2) (flat C)) inferInstance = seen C := by
  change Recovery.Cell.information (↑(flat C) : Set Site) = seen C
  rw [seen_eq_information,flat,Finset.coe_image]

theorem factor_read {C : Finset Sweep.Site} {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : Config → Y} (hf : Measurable[seen C] f) :
    ∃ g : QFTModel.ONModel3D.Pattern 2 (flat C) → Y, Measurable g ∧ ∀ x, g (read (flat C) x) = f x := by
  let fill := fillRegion (flat C) PhaseDiagram.XY.aligned
  have hm := hf.mono (Reveal.seen_le _) le_rfl
  refine ⟨f ∘ fill,hm.comp (continuous_fill (flat C) PhaseDiagram.XY.aligned).measurable,?_⟩
  intro x
  apply CenterPlane.dependsOn_of_observed hf
  rintro _ ⟨s,hs,rfl⟩
  have hmem := Prior.Volume.mem_flat.mpr hs
  simp only [fill,fillRegion,dite_eq_left hmem,LayerBridge.Exterior.read]

theorem inner_read {A C : Finset Sweep.Site} (hA : A ⊆ C) (m : ℕ) :
    ∃ g : QFTModel.ONModel3D.Pattern 2 (flat C) → UniqueCFT.Entropy.Pattern (block m A),
      Measurable g ∧ ∀ x, g (read (flat C) x) = observe (block m A) x :=
  factor_read ((comap_measurable (observe (block m A))).mono
    ((observe_comap _).trans_le ((table_le_seen A m).trans (Reveal.seen_mono
      (Finset.coe_subset.mpr hA)))) le_rfl)

theorem rest_read {B P Q : Finset Sweep.Site} {n : ℕ} (m : ℕ) (A : Finset Sweep.Site)
    (hq : Q ⊆ layer n) (hd : Disjoint P Q) (hb : B ⊆ Q) :
    ∃ g : QFTModel.ONModel3D.Pattern 2 (flat ((layer n \ P) ∪ A)) → Rest B P Q n m,
      Measurable g ∧ ∀ x, g (read (flat ((layer n \ P) ∪ A)) x) = rest B P Q n m x :=
  factor_read ((measurable_rest_seen m hq hd hb).mono
    (Reveal.seen_mono (Finset.coe_subset.mpr Finset.subset_union_left)) le_rfl)

def rimCode (A P : Finset Sweep.Site) (m : ℕ) :
    UniqueCFT.Entropy.Pattern (block m (P \ A)) → Rim A P m :=
  fun q i => q ⟨i.val,by rw [Plane.block_sdiff]; exact i.property⟩

theorem rimCode_cell (A P : Finset Sweep.Site) (m : ℕ) (x : Config) :
    rimCode A P m (Prior.Volume.cell m (P \ A) x) = rim A P m x := by
  funext i
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Condition
end
