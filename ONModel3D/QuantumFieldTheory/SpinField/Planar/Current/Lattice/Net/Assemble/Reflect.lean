module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample

/-!
# The reflection of lattice readings

A reading of the reflected configuration is the reading of the flipped test.
The full state is symmetric, so an even function and its approximation may be
reflected together.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Current.Lattice.Identify (sampled)
open Current.Lattice.Unique (flip flip_flip)
open scoped Topology RealInnerProductSpace

variable {S : LatticeFamily} {a : Spacing} {f g : SpinTest 2}

theorem mirror_twice (x : Site) : axisReflection 0 0 (axisReflection 0 0 x) = x := by
  funext k
  by_cases h : k = 0
  · subst k
    simp [axisReflection]
  · simp [axisReflection, h]

/-- The reflection of a configuration. -/
def turn (σ : SpinConfiguration 2) : SpinConfiguration 2 := σ ∘ axisReflection 0 0

theorem turn_twice (σ : SpinConfiguration 2) : turn (turn σ) = σ :=
  funext fun x => congrArg σ (mirror_twice x)

theorem turn_measurable : Measurable turn :=
  Measurable.of_eval fun x => measurable_pi_apply (axisReflection 0 0 x)

theorem sampled_turn (hS : IsRawField S) (z : Spacing → Spacing) (hfg : ∀ y, g y = f (flip 0 y))
    (σ : SpinConfiguration 2) : sampled z S a (turn σ) f = sampled z S a σ g := by
  have h₁ := (hS a).2 (turn σ) f
  have h₂ := (hS a).2 σ g
  let E : Site ≃ Site := ⟨axisReflection 0 0, axisReflection 0 0, mirror_twice, mirror_twice⟩
  rw [← E.hasSum_iff] at h₂
  have he : S a (turn σ) f = S a σ g := by
    refine h₁.unique (h₂.congr_fun fun x => ?_)
    have hp : g (fun i => a.val * ((axisReflection 0 0 x) i : ℝ)) = f fun i => a.val * (x i : ℝ) := by
      rw [hfg]
      refine congrArg f ?_
      have h := Layer.position_mirror a x
      change (fun i => a.val * ((axisReflection 0 0 x) i : ℝ)) = flip 0 (position a x) at h
      rw [h, Unique.flip_flip]
      rfl
    simp only [Function.comp_apply, E, Equiv.coe_fn_mk, hp]
    rfl
  change (z a).val * S a (turn σ) f = (z a).val * S a σ g
  rw [he]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z F V : Observable}

theorem integral_turn (hν : IsFreeBoundaryState betaChi ν) (hF : Measurable F) :
    (∫ σ, F (turn σ) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure :=
  Shell.integral_flip hν 0 0 hF

/-- The test is reflected in place of the approximation. -/
theorem swap_turn (hν : IsFreeBoundaryState betaChi ν) (hZ : Measurable Z) (hm : Measurable F)
    (hV : Measurable V) (hF : ∀ σ, F (turn σ) = F σ) :
    (∫ σ, Z σ * (F σ - V (turn σ)) ∂ν.toMeasure) =
      ∫ σ, Z (turn σ) * (F σ - V σ) ∂ν.toMeasure := by
  have hc : Measurable fun σ => Z σ * (F σ - V (turn σ)) :=
    hZ.mul (hm.sub (hV.comp turn_measurable))
  rw [← integral_turn hν hc]
  simp only [turn_twice, hF]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
