module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Density.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Density.Root

/-! Realize the two-window joint density with the prescribed codes in the thermal ultraproduct. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane.Arm.Collar (positive_function)
open NonGaussian (betaChi)
open scoped Topology

theorem exists_joint {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hi : Opening.Expands r) (hcorner : Guard.Corner) (hsc : Opening.Buffer.Screens)
    {X Y : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hd : Disjoint X Y)
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y)
    (hrZ : Opening.Regular ρ β μ π G a (X ∪ Y)) (C : Codes μ X Y) :
    ∃ J : Joint β ρ π G a U μ (Light.Plane.nested U W) hd, J.codes = C := by
  have hv := Light.Plane.nested_le U hW
  obtain ⟨ι,hι⟩ := exists_embedding r hS h hsc hu hv hd hZ hrX hrY hrZ C Set.univ MeasurableSet.univ
  obtain ⟨x,hx,hvac⟩ := exists_root r hS h hu ht he hi hcorner hsc hv hoX hbX hXY hd hZ hrX hrY hrZ C
    Set.univ MeasurableSet.univ ι (fun w => (hι w).1)
  obtain ⟨k,hk,hk₀,hk₂,rfl⟩ := positive_function hx
  exact ⟨{
    codes := C
    k := k
    measurable_k := hk
    nonneg := hk₀
    root_memLp := hk₂
    ι := ι
    read := fun w => (hι w).1
    act := fun w => (hι w).2
    vacuum := hvac
    law := density_law C r.mesh r.field hv Set.univ MeasurableSet.univ
      (exists_word r hS h hu hrX hrY C) ι (fun w => (hι w).2) hk₂ hvac },rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
