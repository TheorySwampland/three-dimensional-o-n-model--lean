module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Read

/-! A local magnetic expression inside the annulus gives an
admissible family of magnetic tests there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {b : (Annulus t → ℝ) → Γ} {L : ι → Spin → Γ}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {U : Set (Point 2)}

omit [Countable Γ] in
theorem Seen.localized (ha : Seen Q U (b ∘ Annulus.read t)) (hb : Measurable b)
    (hS : IsRawField S)
    (hu : ∀ x ∈ U, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hs : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ D i) :
    Localized h l j D (id : Annulus t → Annulus t) b := by
  let a : Exterior.Window U → Annulus t := fun f =>
    ⟨f.val,fun x hx => hu x (Classical.byContradiction fun he => hx (f.property x he))⟩
  intro k ε hε
  obtain ⟨F,hF⟩ := ha.event k hε
  refine ⟨F.pull a,?_,hs.mono fun i hi => ?_⟩
  · rw [chargeCost_eq hb]
    exact hF
  exact (outside_scope h hS F (j i)).mono hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
