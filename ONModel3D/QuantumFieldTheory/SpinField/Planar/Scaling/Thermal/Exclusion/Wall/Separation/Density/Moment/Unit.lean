module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Pairing

/-! Match the magnetic field unit of the radial model to the one
on the original lattice, term by term in a power sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward

open Filter MeasureTheory Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial raw)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within outerSpace)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing}
    {O : Set (Point 2)} {a : Block}

open Recovery.Block (Inside)

def rescale (Q : FieldLaw 2) (c : ℝ) : FieldLaw 2 := Q.map (fun ω => c • ω)

variable {c : ℝ} {k : ℕ} {g : Fin k → SpinTest 2}

theorem change_unit (Q : FieldLaw 2) (hc : 0 < c) (g : Fin k → SpinTest 2)
    (a : Fin k → ℝ) (n : Fin k → ℕ) :
    (∫ ω, (∑ i, (a i * (c ^ n i)⁻¹) * (ω (g i))^(n i))^2 ∂(rescale Q c).toMeasure) =
      ∫ ω, (∑ i, a i * (ω (g i))^(n i))^2 ∂Q.toMeasure := by
  have ht : Continuous (fun ω : Field 2 => (∑ i, (a i * (c ^ n i)⁻¹) * (ω (g i))^(n i))^2) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_eval_const (g i)).pow (n i))).pow 2
  have hm : Continuous (fun ω : Field 2 => c • ω) := by fun_prop
  rw [rescale,ProbabilityMeasure.toMeasure_map,integral_map hm.measurable.aemeasurable
    ht.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω => congrArg (· ^ 2)
    (Finset.sum_congr rfl fun i _ => ?_))
  change a i * (c ^ n i)⁻¹ * (c * ω (g i))^(n i) = _
  rw [mul_pow,mul_assoc,← mul_assoc (c ^ n i)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),
    one_mul]

theorem rescaled_bound (hp : 0 < c)
    (hm : HasProducts (rescale Q c)) (hk : RepresentsCompactMoments (rescale Q c) K)
    (hl : ConformalLaw (rescale Q c) Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ξ : Magnetic K Δ) (hg : ∀ i, Inside (outside x r) (g i))
    (a : Fin k → ℝ) (n : Fin k → ℕ) :
    (∑ i, a i * ((c ^ n i)⁻¹ *
      ⟪ξ,Current.Lattice.Unique.image K hm Δ x r (power hm Δ (hg i) (n i))⟫))^2 ≤
      (1 + ‖ξ‖^2) * ∫ ω, (∑ i, a i * (ω (g i))^(n i))^2 ∂Q.toMeasure := by
  have hb := bound hm hk hl hc ξ hg (fun i => a i * (c ^ n i)⁻¹) n
  rw [change_unit Q hp g a n] at hb
  simpa only [mul_assoc] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward
end
