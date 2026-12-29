module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Localization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Local

/-! Compressing true lattice readings into the magnetic field: the
weak limit of readings confined to a shrinking strip over a closed
rectangle belongs to its magnetic germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory Transport Strong
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Strong.Magnetic (info info_mono)
open Footprint (planeLift)
open Local (rectangle neighborhood)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include r hν hS ha hl hn

theorem Realization.box {D : Set (Point 2)} (hd : Block.Unit.Rectangular D) :
    Transports ρ ν.toMeasure μ π G
      (fun n => Cell.information (location (a n) ⁻¹' D)) (info D) := by
  simpa only [iSup_const,Set.iUnion_const] using
    r.boxes hν hS ha hl hn (D := fun _ : Unit => D) (fun _ => hd)
      (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))

theorem Realization.rectangle_limit {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ} {e : ι → ℝ} {A : ι → Set Site}
    (hk : Tendsto k l atTop) (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ rectangle u v,
      dist (location (a (k i)) x) (planeLift y) ≤ e i)
    {C : ℝ} {f : ι → Lp ℝ 2 ρ} {y : Lp ℝ 2 μ.toMeasure}
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hf : ∀ᶠ i in l, f i ∈ lpMeas ℝ ℝ ((Cell.information (A i)).comap (π (k i))) 2 ρ)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => ⟪embed r.field x, f i⟫) l (𝓝 ⟪x, y⟫)) :
    y ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' rectangle u v)) 2 μ.toMeasure := by
  rw [Local.germ_eq hre him]
  exact r.localize (A := fun i => Cell.information (A i))
    (fun j => r.box hν hS ha hl hn (Local.neighborhood_rectangular hre him j))
    (fun _ _ h => info_mono (Local.neighborhood_antitone u v h))
    hk (Local.eventually_information (a := fun i => a (k i)) hre him he hA) hb hf hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
