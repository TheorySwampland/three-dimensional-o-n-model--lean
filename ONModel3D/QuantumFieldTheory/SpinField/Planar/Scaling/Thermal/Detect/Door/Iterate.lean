module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Insert
import Mathlib.Tactic.Ring

/-! Keep the sign at a new insertion until the other insertions have
been bounded. The constant does not depend on the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ} {L : Type}
  {x : L → Site} {F P Q : L → Observable} {M : L → ℝ}

private theorem iterate
    (hx : Pairwise fun i j => 32 * (s : ℝ) ≤ ‖x i - x j‖)
    (hf : ∀ i, Near s (x i) (F i)) (hp : ∀ i, Near s (x i) (P i))
    (hq : ∀ i, Near s (x i) (Q i)) (hn : ∀ i σ, 0 ≤ Q i σ) (hm : ∀ i, 0 ≤ M i)
    (he : ∀ i H, Far s (x i) H →
      (∫ σ, F i σ * H σ ∂ν.toMeasure) = ∫ σ, P i σ * H σ ∂ν.toMeasure)
    (hu : ∀ i H, Far s (x i) H → (∀ σ, 0 ≤ H σ) →
      (∫ σ, |P i σ| * H σ ∂ν.toMeasure) ≤ M i * ∫ σ, Q i σ * H σ ∂ν.toMeasure)
    (t : Finset L) {H : Observable} (hh : ∀ i ∈ t, Far s (x i) H) :
    |∫ σ, (∏ i ∈ t, F i σ) * H σ ∂ν.toMeasure| ≤
      (∏ i ∈ t, M i) * ∫ σ, (∏ i ∈ t, Q i σ) * |H σ| ∂ν.toMeasure := by
  classical
  induction t using Finset.induction_on generalizing H with
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    exact abs_integral_le_integral_abs
  | insert i t hi ih =>
    have hi' (j : L) (hj : j ∈ t) : j ≠ i := fun he => hi (he ▸ hj)
    have hhi := hh i (Finset.mem_insert_self _ _)
    have h₁ := he i _ ((Far.prod (f := F) (t := t)
      (fun j hj => (hf j).far (hx (hi' j hj)))).mul hhi)
    have h₂ := ih (H := fun σ => P i σ * H σ) (fun j hj =>
      ((hp i).far (hx (hi' j hj).symm)).mul (hh j (Finset.mem_insert_of_mem hj)))
    have h₃ := hu i _ ((Far.prod (f := Q) (t := t)
      (fun j hj => (hq j).far (hx (hi' j hj)))).mul hhi.abs)
      (fun σ => mul_nonneg (Finset.prod_nonneg (fun j _ => hn j σ)) (abs_nonneg _))
    simp only [Finset.prod_insert hi, mul_assoc]
    rw [h₁]
    simp_rw [mul_left_comm (P i _) (∏ j ∈ t, F j _) (H _)]
    refine h₂.trans ?_
    simp_rw [abs_mul, mul_left_comm (∏ j ∈ t, Q j _) |P i _| |H _|]
    rw [mul_left_comm (M i)]
    exact mul_le_mul_of_nonneg_left h₃ (Finset.prod_nonneg (fun j _ => hm j))

/-- Simultaneously eliminate all signed insertions, leaving positive
deletion factors at their respective outer boundaries. -/
theorem replace_family (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)),
        Row β ν → ∀ (L : Type) [Fintype L] (s : ℕ), 1 ≤ s →
      ∀ (x : L → Site) (Z : L → Observable) (H : Observable),
        (Pairwise fun i j => 32 * (s : ℝ) ≤ ‖x i - x j‖) →
        (∀ i, Continuous (Z i)) → (∀ i, DependsOn (Z i) (box s : Set Site)) →
        (∀ i, Far s (x i) H) →
        |∫ σ, (∏ i, Z i (shift (x i) σ)) * H σ ∂ν.toMeasure| ≤
          (C ^ Fintype.card L * ∏ i, prediction β (Z i) s) *
            ∫ σ, (∏ i, factor β ν (localCut s (x i)) σ) * |H σ| ∂ν.toMeasure := by
  obtain ⟨C,hC,hu⟩ := insertion ht
  refine ⟨C,hC,?_⟩
  intro β ν hν L _ s hs x Z H hx hc hd hh
  have hm (i) : 0 ≤ C * prediction β (Z i) s := by
    rw [prediction_wall (hc i).measurable]
    exact mul_nonneg hC.le (integral_nonneg fun _ => abs_nonneg _)
  have h := iterate hx (fun i => near_shift (x i) (hc i) (hd i))
    (fun i => near_shift (x i) (predict_continuous s (hc i)) (predict_depends hs (hc i) (hd i)))
    (Q := fun i => factor β ν (localCut s (x i)))
    (fun i => ⟨continuous_factor _ _, localRim s (x i),
      factor_depends ν (localCut_ends hs _), fun _ h => localRim_le h⟩)
    (fun i σ => (factor_pos _ _ σ).le) hm (fun i _ => replace hν hs (hc i))
    (fun i G => hu β ν hν s hs (x i) (Z i) G (hc i) (hd i)) Finset.univ
    (H := H) (fun i _ => hh i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
