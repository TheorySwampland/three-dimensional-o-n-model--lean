module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Mix
import Mathlib.Tactic.Linarith

/-! Products of two bounded readings on the same thermal row
converge to the product of the corresponding magnetic limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Contact.Outer.Multiply
open Recovery.Plane.Hole (Reading)
open scoped Topology

export Recovery.Plane.Arm.Collar (mesh_of_rows mul_close integral_mul_limit)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {D : Set ℂ} {b c : ℕ → Reading} {f g : Field 2 → ℝ}

/-- The product of two readings of one side has the product limit. -/
theorem Reads.multiply (hπ : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (β i)).toMeasure)
    (hG : MeasurePreserving G ρ μ.toMeasure)
    (hb : Reads ρ π G a U D b f) (hc : Reads ρ π G a U D c g) :
    Reads ρ π G a U D (fun i => Magnetic.multiply (b i) (c i)) (fun φ => f φ * g φ) := by
  refine ⟨?_,hb.2.1.mul hc.2.1,fun φ => ?_,?_⟩
  · filter_upwards [hb.1,hc.1] with i h₁ h₂ k hk
    exact (Finset.mem_union.mp hk).elim (h₁ k) (h₂ k)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc.2.2.1 φ)).trans (hb.2.2.1 φ)
  have hs := (hb.2.2.2.add hc.2.2.2).const_mul 2
  simp only [add_zero,mul_zero] at hs
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hs
  have i₁ : Integrable (fun ξ => ((b i).value (π i ξ) - f (G ξ))^2) ρ :=
    ((reading_memLp hπ b i).sub (limit_memLp hG hb.2.1 hb.2.2.1)).integrable_sq
  have i₂ : Integrable (fun ξ => ((c i).value (π i ξ) - g (G ξ))^2) ρ :=
    ((reading_memLp hπ c i).sub (limit_memLp hG hc.2.1 hc.2.2.1)).integrable_sq
  calc
    _ ≤ ∫ ξ, 2 * (((b i).value (π i ξ) - f (G ξ))^2 + ((c i).value (π i ξ) - g (G ξ))^2) ∂ρ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((i₁.add i₂).const_mul 2)
        (.of_forall fun ξ => ?_)
      have h := mul_close (x := (b i).value (π i ξ)) (y := (c i).value (π i ξ)) (y' := g (G ξ))
        ((c i).le_one _) (hb.2.2.1 (G ξ))
      change ((b i).value (π i ξ) * (c i).value (π i ξ) - f (G ξ) * g (G ξ))^2 ≤ _
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
      nlinarith only [sq_nonneg (|(b i).value (π i ξ) - f (G ξ)| - |(c i).value (π i ξ) - g (G ξ)|),
        sq_abs ((b i).value (π i ξ) - f (G ξ)),sq_abs ((c i).value (π i ξ) - g (G ξ))]
    _ = _ := by rw [integral_const_mul,integral_add i₁ i₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
