module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Entry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Read
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Angular cylinders contained in a finite square generate its
full Borel sigma algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Positive.Rank (Patch)
open Equator.Plane.Bridge (code_embedding place_surj)
open MeasurableSpace

def events (h : ℕ) : Set (Set (Positive.Config (Patch h))) :=
  {E | ∃ (s : Finset Bit) (hs : Within h s) (x : Row s), cell hs x = E}

theorem Within.union (hs : Within h s) (ht : Within h t) : Within h (s ∪ t) := by
  intro i hi
  rw [area,Finset.image_union] at hi
  exact (Finset.mem_union.mp hi).elim (hs i) (ht i)

theorem events_pi (h : ℕ) : IsPiSystem (events h) := by
  rintro _ ⟨s,hs,x,rfl⟩ _ ⟨t,ht,y,rfl⟩ ⟨w,hw,hv⟩
  let z : Row (s ∪ t) := fun j =>
    Equator.Plane.digit j.val.2 (w (address (hs.union ht) j))
  refine ⟨s ∪ t,hs.union ht,z,?_⟩
  ext u
  constructor
  · intro hu
    refine ⟨fun i => ?_,fun i => ?_⟩
    · exact (hu ⟨_,Finset.mem_union_left _ i.property⟩).trans (hw i)
    exact (hu ⟨_,Finset.mem_union_right _ i.property⟩).trans (hv i)
  rintro ⟨h₁,h₂⟩ i
  rcases Finset.mem_union.mp i.property with hi|hi
  · exact (h₁ ⟨_,hi⟩).trans (hw ⟨_,hi⟩).symm
  exact (h₂ ⟨_,hi⟩).trans (hv ⟨_,hi⟩).symm

private theorem digit_read (v : Patch h) (n : ℕ) :
    Measurable[generateFrom (events h)] (fun w : Positive.Config (Patch h) =>
      Equator.Plane.digit n (w v)) := by
  have hv : exchange v.val ∈ level 0 0 := by
    change v.val (axis 0) = 0
    simpa [axis] using (Finset.mem_filter.mp v.property).2
  obtain ⟨i,hi⟩ := place_surj hv
  let a : Bit := (i,n)
  have hs : Within h {a} := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_singleton.mp hu]
    change exchange (place i) ∈ square h
    rw [hi,twice]
    exact v.property
  have he (j : ↥({a} : Finset Bit)) : address hs j = v := by
    apply Subtype.ext
    change exchange (place j.val.1) = _
    rw [Finset.mem_singleton.mp j.property]
    exact (congrArg exchange hi).trans (twice _)
  intro B _
  let f (b : B) : Row {a} := fun _ => b.val
  have eq : (fun w : Positive.Config (Patch h) => Equator.Plane.digit n (w v)) ⁻¹' B =
      ⋃ b : B, cell hs (f b) := by
    ext w
    rw [Set.mem_iUnion]
    constructor
    · intro h'
      refine ⟨⟨_,h'⟩,fun j => ?_⟩
      rw [he j,Finset.mem_singleton.mp j.property]
    rintro ⟨b,hb⟩
    have h' := hb ⟨a,Finset.mem_singleton_self _⟩
    rw [he] at h'
    change Equator.Plane.digit n (w v) = b.val at h'
    change Equator.Plane.digit n (w v) ∈ B
    rw [h']
    exact b.property
  rw [eq]
  exact MeasurableSet.iUnion fun b => measurableSet_generateFrom ⟨{a},hs,f b,rfl⟩

theorem events_generate (h : ℕ) :
    (inferInstance : MeasurableSpace (Positive.Config (Patch h))) = generateFrom (events h) := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · change MeasurableSpace.pi ≤ _
    rw [pi_eq_generateFrom_projections]
    apply generateFrom_le
    rintro _ ⟨i,B,hB,rfl⟩
    have hm : Measurable[generateFrom (events h)] (fun w : Positive.Config (Patch h) => w i) := by
      apply code_embedding.measurable_comp_iff.mp
      exact @Measurable.of_eval (Positive.Config (Patch h)) ℕ (fun _ => Bool)
        (generateFrom (events h)) _ _ (digit_read i)
    exact hm hB
  rintro _ ⟨s,hs,x,rfl⟩
  exact cell_measurable hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
