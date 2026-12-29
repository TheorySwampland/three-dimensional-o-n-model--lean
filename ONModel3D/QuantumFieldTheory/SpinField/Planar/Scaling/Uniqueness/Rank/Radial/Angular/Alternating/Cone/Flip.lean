module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Turn

/-! The same half-turn on both legs fixes the vacuum and acts on the
compressed cone by its restriction to the chosen magnetic level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double

open Critical.Interaction (Kernel)
open Thermal.Dose
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum)

variable {K : Kernel 2} {Δ : ℝ} {C : ProperCone ℝ (Copies K Δ)}
    {E : Submodule ℝ (Magnetic K Δ)}

theorem compressed_flip (g : Geometry K Δ)
    (hE : ∀ i : Fin 3, ∀ y ∈ E, Leg.flip K Δ i y ∈ E)
    (hC : ∀ i : Fin 3, ∀ v ∈ C, both (Leg.flip K Δ i) (Leg.flip K Δ i) v ∈ C)
    (i : Fin 3) (y : E) (hy : y ∈ compressed C E (vacuum K Δ)) :
    (⟨Leg.flip K Δ i y.val,hE i _ y.property⟩ : E) ∈ compressed C E (vacuum K Δ) := by
  have h := hC i _ (mem_compressed.mp hy)
  rw [both_wedge,flip_vacuum g] at h
  exact mem_compressed.mpr h

theorem compressed_axis (g : Geometry K Δ)
    (hE : ∀ i : Fin 3, ∀ y ∈ E, Leg.flip K Δ i y ∈ E)
    (hC : ∀ i : Fin 3, ∀ v ∈ C, both (Leg.flip K Δ i) (Leg.flip K Δ i) v ∈ C) :
    ∃ R : Neutral.Turns (compressed C E (vacuum K Δ)),
      ∀ i x, (R.move i x).val = Leg.flip K Δ i x.val :=
  Level.turns g hE (compressed_flip g hE hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double
end
