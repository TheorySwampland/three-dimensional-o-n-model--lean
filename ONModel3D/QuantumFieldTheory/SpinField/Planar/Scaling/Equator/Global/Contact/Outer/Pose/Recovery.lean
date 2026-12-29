module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Enlargement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior

/-! Inner recovery follows from the sheet tests. The exterior weak
limit uses the positive margin between adjacent collar parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter MeasureTheory Critical StatisticalMechanics UniqueCFT.Entropy
open Plane.Bridge (Config)
open Recovery.Plane (Realization)
open Loop.Time
open Loop.Time.Light.Plane (localNet origin)
open Recovery.Strong.Mesh (field)
open NonGaussian (betaChi)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include r hν hS ha hlim hμ in
theorem collar_limit : CollarLimit r := by
  intro A B u v s hu hv _ _ _
  exact Recovery.Plane.Footprint.Exterior.collar r hν hS ha hlim hμ A B hu hv

include r hν hS ha hlim hμ ht ha' in
theorem enlargement_of_expands (hU : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (hi : Recovery.Plane.Contact.Interior.Expands r)
    (hprod : SeparatedProducts hν hV (ht.mono_left hU))
    (hr : Sweep.PlanarRigid (origin hν hV (ht.mono_left hU)) (localNet hν hV (ht.mono_left hU))) :
    Lower.Enlargement (origin hν hV (ht.mono_left hU)) (localNet hν hV (ht.mono_left hU)) t V := by
  exact enlargement r hν hS ha hlim hμ ht ha' hU hV
    (fun _ h => Recovery.Plane.Contact.interior r hi h)
    (collar_limit r hν hS ha hlim hμ) hprod hr

include r hν hS ha hlim hμ ht ha' in
theorem enlargement_of_sheet (hU : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (hs : ∀ (U' : Ultrafilter ℕ) (hu : (U' : Filter ℕ) ≤ atTop),
      ∃ (V' : Ultrafilter Light.Index) (hv : (V' : Filter Light.Index) ≤ Light.mesh U'),
        Recovery.Plane.Sheet.Separated hν hu hv ht r)
    (hprod : SeparatedProducts hν hV (ht.mono_left hU))
    (hr : Sweep.PlanarRigid (origin hν hV (ht.mono_left hU)) (localNet hν hV (ht.mono_left hU))) :
    Lower.Enlargement (origin hν hV (ht.mono_left hU)) (localNet hν hV (ht.mono_left hU)) t V := by
  exact enlargement_of_expands r hν hS ha hlim hμ ht ha' hU hV
    (Recovery.Plane.Sheet.expands r hν hS ha hlim hμ ht ha' hs) hprod hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
