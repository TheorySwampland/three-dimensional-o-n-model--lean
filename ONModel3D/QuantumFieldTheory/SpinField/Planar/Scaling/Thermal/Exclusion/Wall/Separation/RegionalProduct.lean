module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorRegion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorCell

/-! An exterior angular table may have arbitrarily many entries and
need not fill out the rectangular regions used in the sector proof.
Only those enlarged regions carry the weak deletion tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology
open QFTInfra.Foundation
open Recovery

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {U : Ultrafilter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {x : Ω → I → ℝ} {g : Sheet h (U : Filter ι) j t I}
  {L B H J R : ι → Set Site}
  {Γ : Type*} {V : ι → Γ → ProbabilityMeasure Spin} {A : Γ → ProbabilityMeasure Ω}
  {E : Γ → Set (Point 2)} {D : Γ → ι → Set Site}

theorem Shared.rectangles
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j (U : Filter ι) atTop) (hx : Measurable x) (hz : Measurable z)
    (hl : g.On L) (hs : ∀ᶠ i in (U : Filter ι), L i ∩ H i ⊆ J i ∧ B i ⊆ H i)
    (hr : Recovers h (U : Filter ι) j t J R) (hq : M.toMeasure.map z = Q.toMeasure)
    (hf : ∀ F : Decision I, FixedJoint h (U : Filter ι) j (fun i => predictOld (J i) (g.score F i))
      M z (fun ω => F.read (x ω)))
    (ha : ∀ k, (A k).toMeasure.map z ≪ Q.toMeasure)
    (hb : ∀ k, ∀ᶠ i in (U : Filter ι), B i ⊆ location (Window.mesh h (j i)) ⁻¹' E k)
    (he : ∀ k, Block.Unit.Rectangular (E k))
    (ht : ∀ k, FixedExterior h (U : Filter ι) j g (E k)
      (fun i => (V i k).toMeasure) (A k) x z)
    (hd : ∀ k, Discards h (U : Filter ι) j g (fun i => location (Window.mesh h (j i)) ⁻¹' E k) (fun i => (V i k).toMeasure)) :
    Shared h (U : Filter ι) j g B (fun i => replaced (H i) (J i)) V M.toMeasure A x :=
  Shared.of_carriers hν hS hj hz (Carries.reference hν hS hj hl hs hr hx hz hq hf)
    (fun k => Carries.sector hν hS hj hx hz (ha k)
      ((hb k).mono fun _ hi => ⟨hi,Set.Subset.rfl⟩)
      (Regional.rectangle h hν hS hQ hj (he k) (hb k)) (ht k) (hd k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
