module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Global.FromStrip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction

/-! Generation and products on the physical plane of a nonzero magnetic subsequential limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical


open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open scoped Topology

open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)

include hS ha hl hn he

theorem generation : Lower.Surface.Generation hν (nested_le U hW) (ht.mono_left hu) := by
  obtain ⟨ρ,hρ,π,F,r⟩ := exists_realization hS hl
  exact Multiply.generation_of_strip r hν hS ha hl hn hu hW ht he
    (fun _ hi => Light.Slab.Band.estimate.strip hν hW (ht.mono_left hi))

theorem products : SeparatedProducts hν (nested_le U hW) (ht.mono_left hu) := by
  obtain ⟨ρ,hρ,π,F,r⟩ := exists_realization hS hl
  exact Multiply.products_of_strip r hν hS ha hl hn hu hW ht he
    (fun _ hi => Light.Slab.Band.estimate.strip hν hW (ht.mono_left hi))

theorem enlargement (hr : Sweep.PlanarRigid Ω N) :
    Lower.Enlargement Ω N t (nested U W) := by
  obtain ⟨ρ,hρ,π,F,r⟩ := exists_realization hS hl
  exact enlargement_of_strip r hν hS ha hl hn hu hW ht he
    (fun _ hi => Light.Slab.Band.estimate.strip hν hW (ht.mono_left hi)) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical
end
