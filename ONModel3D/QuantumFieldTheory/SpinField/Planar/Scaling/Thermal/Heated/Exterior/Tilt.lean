module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Interior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free

/-! Lowering a finite set of bonds within a free volume. The
tilted expectation is an ordinary angular average with the
decreased couplings, including for a general circle character. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {β γ d : ℝ}

private theorem weight_tilt (γ : ℝ) (hs : S ⊆ incidentBonds Ω) (u : LatticeBond → ℝ)
    (η : Pattern 2 Ω) :
    bondTilt 2 S u (fillRegion Ω aligned η) * weight γ Ω 0 η =
      angleWeight (bondCharge Ω) (decrease (freeCoupling γ Ω Ω) (cut S u Ω) 1)
        1 (points ↥Ω η) := by
  have he := free_weight γ (Finset.Subset.refl Ω) η
  rw [angleWeight_decrease,one_mul,← tiltExponent_fill hs u,aligned_bondPhase,mul_comm]
  exact congrArg (· * Real.exp _) he

theorem tilt (γ : ℝ) (hs : S ⊆ incidentBonds Ω) (u : LatticeBond → ℝ)
    (h : Λ ⊆ Ω) (p : Charge ↥Λ) :
    readings (freeLaw γ Ω) (observe (chargeTest p 1) * bondTilt 2 S u) /
      readings (freeLaw γ Ω) (bondTilt 2 S u) =
    angleAverage (bondCharge Ω) (decrease (freeCoupling γ Ω Ω) (cut S u Ω) 1)
      1 (realTest (extendCharge h p) 1) := by
  let W := angleWeight (bondCharge Ω) (decrease (freeCoupling γ Ω Ω) (cut S u Ω) 1) 1
  have he (G : (↥Ω → Circle) → ℝ) :=
    (points_preserving ↥Ω).integral_comp (points ↥Ω).measurableEmbedding G
  rw [readings,readings,freeLaw,integral_volumeLaw,integral_volumeLaw,finiteExpectation,
    finiteExpectation,angleAverage,partition,← he W,← he (fun z => realTest (extendCharge h p) 1 z * W z)]
  dsimp only
  rw [div_div_div_cancel_right₀ (StatisticalMechanics.partition_pos (N := 2) γ Ω 0).ne']
  simp only [ContinuousMap.mul_apply,observe_charge_fill h,mul_assoc,weight_tilt γ hs,W]

theorem tilt_lower (hβ : 0 ≤ γ-d) (hd : 0 ≤ d) (h : Λ ⊆ Ω)
    (hs : ∀ e ∈ S, e.1 ∈ Ω ∧ target e ∈ Ω) (p : Charge ↥Λ) :
    readings (freeLaw (γ-d) Ω) (observe (chargeTest p 1)) ≤
      readings (freeLaw γ Ω) (observe (chargeTest p 1) * bondTilt 2 S (fun _ => d)) /
        readings (freeLaw γ Ω) (bondTilt 2 S (fun _ => d)) := by
  have hS : S ⊆ incidentBonds Ω := fun e he => mem_incident.mpr (.inl (hs e he).1)
  rw [tilt γ hS _ h,readings_free (γ-d) h (Finset.Subset.refl Ω)]
  refine comparison _ (freeCoupling_nonneg hβ Ω Ω) ?_ _ _ _
  intro e
  by_cases he : e.val ∈ S
  · simp only [freeCoupling,ite_eq_left (hs e.val he),decrease,cut,ite_eq_left he,one_mul,le_refl]
  simp only [decrease,cut,ite_eq_right he,mul_zero,sub_zero]
  exact freeCoupling_le hβ (sub_le_self _ hd) (Finset.Subset.refl Ω) e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
