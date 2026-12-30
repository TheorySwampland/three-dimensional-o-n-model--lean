module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Condition.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row

/-! Uniform conditioning on the observed ring digits at a fixed thermal
volume. The required resolution may depend on the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator Equator.Contact.Outer Equator.Contact.Outer.Entry
open StatisticalMechanics.PhaseDiagram
open Equator.Plane (block layer)
open Equator.Plane.Bridge (Config)
open Equator.Prior (flat)
open StatisticalMechanics.LayerBridge.Exterior (read)
open Recovery.Relay.Label (centered ringCode ringCode_measurable ringCode_read)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Equator.Contact.Outer.Entry.Condition (Rest rimCode)

private theorem pair_comap {I Y : Type*} [MeasurableSpace I] [MeasurableSpace Y]
    (u : Config → I) (v : Config → Y) :
    MeasurableSpace.comap (fun x => (u x,v x)) inferInstance =
      MeasurableSpace.comap u inferInstance ⊔ MeasurableSpace.comap v inferInstance :=
  MeasurableSpace.comap_prodMk u v

variable {A B P Q : Finset Sweep.Site} {n : ℕ}

/-- On a fixed free-state layer the same late digit depth works for
every finite label and every bounded exterior-dependent test. -/
theorem fixed_conditioning (β : Length.Band)
    (hb : B ⊆ Q) (hd : Disjoint P Q) (hq : Q ⊆ layer n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ∀ {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I],
      ∀ (a : Head A P m → I) (F : Rest B P Q n m → Head A P m → ℝ),
      (∀ j x, 0 ≤ F j x ∧ F j x ≤ 1) →
      let g := rest B P Q n m
      let L := MeasurableSpace.comap (a ∘ head A P m) inferInstance ⊔ seen ↑(P \ A)
      let L' := MeasurableSpace.comap (Label.tag a ∘ head A P m) inferInstance
      letI : MeasurableSpace Config := MeasurableSpace.pi
      |(∫ x, centered (m := MeasurableSpace.pi) (XY.freeState β).toMeasure L' (F (g x) ∘ head A P m) x ∂(XY.freeState β).toMeasure) -
        ∫ x, centered (m := MeasurableSpace.pi) (XY.freeState β).toMeasure L (F (g x) ∘ head A P m) x ∂(XY.freeState β).toMeasure| ≤ ε := by
  let C := (layer n \ P) ∪ A
  let Z := P \ A
  have hCZ : Disjoint C Z := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1
    · exact (Finset.mem_sdiff.mp hy).2 h
  filter_upwards [fixed_ring_conditioning (Detect.Row.of_band β).free (Prior.Volume.flat_disjoint hCZ) hε] with m hm
  intro I _ _ _ a F hF
  obtain ⟨u,hu,hu'⟩ := Equator.Contact.Outer.Entry.Condition.inner_read (C := C) Finset.subset_union_right m
  obtain ⟨g,hg,hg'⟩ := Equator.Contact.Outer.Entry.Condition.rest_read m A hq hd hb
  let assemble (p : UniqueCFT.Entropy.Pattern (block m Z))
      (v : QFTModel.ONModel3D.Pattern 2 (flat C)) : Head A P m :=
    (u v,rimCode A P m p)
  let lab p v := a (assemble p v)
  let test (j : Rest B P Q n m)
      (v : QFTModel.ONModel3D.Pattern 2 (flat C) × QFTModel.ONModel3D.Pattern 2 (flat Z)) :=
    F j (assemble (ringCode m Z v.2) v.1)
  have hl p : Measurable (lab p) :=
    (measurable_of_finite a).comp (hu.prodMk measurable_const)
  have ht j : Measurable (test j) :=
    (measurable_of_finite (F j)).comp ((hu.comp measurable_fst).prodMk
      ((measurable_of_finite (rimCode A P m)).comp ((ringCode_measurable m Z).comp measurable_snd)))
  have h := hm (a := lab) (g := g) (F := test) hl hg
    ⟨rest B P Q n m PhaseDiagram.XY.aligned⟩ ht (fun _ _ => hF _ _)
  have hrest (x : Config) : g (read (flat C) x) = rest B P Q n m x := hg' x
  have hlabel (x : Config) :
      lab (Prior.Volume.cell m Z x) (read (flat C) x) = (a ∘ head A P m) x := by
    simp only [lab,assemble,hu',Z,Equator.Contact.Outer.Entry.Condition.rimCode_cell,Function.comp_apply,head]
  have htest (j : Rest B P Q n m) :
      test j ∘ (fun x => (read (flat C) x,read (flat Z) x)) = F j ∘ head A P m := by
    funext x
    simp only [Function.comp_apply,test,assemble,ringCode_read,hu',Z,Equator.Contact.Outer.Entry.Condition.rimCode_cell,head]
  have hbits :
      MeasurableSpace.comap (Prior.Volume.cell m Z) inferInstance = Equator.Plane.Bridge.Bits.table (block m Z) :=
    observe_comap _
  simpa only [hlabel,htest,hrest,pair_comap,Equator.Contact.Outer.Entry.Condition.read_comap,hbits,tag_comap,Z] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
