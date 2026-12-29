module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Localization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Local.Union

/-! A weak limit of lattice readings confined to a shrinking neighbourhood
of a finite separated family of rectangles is measurable in their joint germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory Transport Strong
open NonGaussian (betaChi)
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

theorem Realization.rectangles_limit {I : Type} [Fintype I] {u v : I → ℂ}
    (hre : ∀ b, (u b).re ≤ (v b).re) (him : ∀ b, (u b).im ≤ (v b).im)
    (hd : Pairwise fun b c => Disjoint (rectangle (u b) (v b)) (rectangle (u c) (v c)))
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ} {e : ι → ℝ} {A : ι → Set Site}
    (hk : Tendsto k l atTop) (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ Local.Union.patch u v,
      dist (location (a (k i)) x) (planeLift y) ≤ e i)
    {C : ℝ} {f : ι → Lp ℝ 2 ρ} {y : Lp ℝ 2 μ.toMeasure}
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hf : ∀ᶠ i in l, f i ∈ lpMeas ℝ ℝ ((Cell.information (A i)).comap (π (k i))) 2 ρ)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => ⟪embed r.field x, f i⟫) l (𝓝 ⟪x, y⟫)) :
    y ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.Union.patch u v)) 2 μ.toMeasure := by
  obtain ⟨n₀,hsep⟩ := Local.Union.exists_disjoint hre him hd
  rw [Local.Union.germ_eq hre him n₀]
  exact r.localize (A := fun i => Cell.information (A i))
    (fun j => r.boxes hν hS ha hl hn (D := fun b => neighborhood (u b) (v b) (j+n₀))
      (fun b => Local.neighborhood_rectangular (hre b) (him b) (j+n₀)) (hsep j))
    (Local.Union.info_antitone u v n₀) hk
    (fun j => Local.Union.eventually_information (a := fun i => a (k i)) hre him he hA (j+n₀)) hb hf hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
