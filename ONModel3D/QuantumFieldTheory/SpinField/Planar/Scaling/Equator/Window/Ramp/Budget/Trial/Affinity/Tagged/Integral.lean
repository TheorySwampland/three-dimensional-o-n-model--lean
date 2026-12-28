module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged.Definition
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent angular changes of variables on the two tables
multiply both observations by the same positive number. A relative
pointwise estimate therefore integrates with its original constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Gap.Arm.Uncolored

variable {V : Type} [Fintype V] [DecidableEq V]
    (f g : V → V) (i j : V)

def signs (i : V) := Finset.univ.filter (fun r : V → Bool => r i = true)

theorem card_pos (i : V) : 0 < ((signs i).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun _ => true,by simp [signs]⟩)

def total (P : (V → Circle) × (V → Circle) → ℝ) (t : (V → Circle) × (V → Circle)) :=
  ∑ r ∈ signs i, ∑ s ∈ signs j, P (flip f r t.1,flip g s t.2)

variable {P Q : (V → Circle) × (V → Circle) → ℝ}

theorem continuous_total (hP : Continuous P) : Continuous (total f g i j P) :=
  continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ =>
    hP.comp (((continuous_flip f r).comp continuous_fst).prodMk
      ((continuous_flip g s).comp continuous_snd))

theorem integral_total (hP : Continuous P) :
    (∫ t, total f g i j P t ∂((XY.product V).prod (XY.product V))) =
    ((signs i).card : ℝ) * (signs j).card * ∫ t, P t ∂((XY.product V).prod (XY.product V)) := by
  let μ := (XY.product V).prod (XY.product V)
  let L (r s : V → Bool) := Prod.map (flip f r) (flip g s)
  have hc (r s) : Continuous (P ∘ L r s) :=
    hP.comp (((continuous_flip f r).comp continuous_fst).prodMk
      ((continuous_flip g s).comp continuous_snd))
  have he (r s) : (∫ t, (P ∘ L r s) t ∂μ) = ∫ t, P t ∂μ := by
    have hm : MeasurePreserving (L r s) μ μ := (flip_preserving f r).prod (flip_preserving g s)
    simp only [Function.comp_apply]
    rw [← integral_map hm.measurable.aemeasurable hP.aestronglyMeasurable,hm.map_eq]
  change (∫ t, ∑ r ∈ signs i, ∑ s ∈ signs j, (P ∘ L r s) t ∂μ) = _
  have hi (r s) : Integrable (P ∘ L r s) μ :=
    (hc r s).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht (r) : Integrable (fun t => ∑ s ∈ signs j, (P ∘ L r s) t) μ :=
    integrable_finsetSum _ fun s _ => hi r s
  rw [integral_finsetSum _ (fun r _ => ht r)]
  simp_rw [integral_finsetSum _ (fun s _ => hi _ s), he]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem integrate (hP : Continuous P) (hQ : Continuous Q) {Z D : ℝ}
    (h : ∀ t, |total f g i j P t * Z - total f g i j Q t| ≤ D * total f g i j Q t) :
    |(∫ a, ∫ b, P (a,b) ∂XY.product V ∂XY.product V) * Z -
        (∫ a, ∫ b, Q (a,b) ∂XY.product V ∂XY.product V)| ≤
      D * ∫ a, ∫ b, Q (a,b) ∂XY.product V ∂XY.product V := by
  let μ := (XY.product V).prod (XY.product V)
  have hp : Integrable (total f g i j P) μ :=
    (continuous_total f g i j hP).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hq : Integrable (total f g i j Q) μ :=
    (continuous_total f g i j hQ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh : |∫ t, total f g i j P t * Z - total f g i j Q t ∂μ| ≤
      ∫ t, D * total f g i j Q t ∂μ :=
    abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hq.const_mul D) (ae_of_all _ h))
  rw [integral_sub (hp.mul_const _) hq, integral_const_mul, integral_mul_const,
    integral_total f g i j hP, integral_total f g i j hQ] at hh
  have h₁ : Integrable P μ := hP.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable Q μ := hQ.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc := mul_pos (card_pos i) (card_pos j)
  rw [mul_assoc _ (∫ t, P t ∂μ), ← mul_sub, abs_mul, abs_of_pos hc,
    mul_left_comm D, integral_prod _ h₁, integral_prod _ h₂] at hh
  exact le_of_mul_le_mul_left hh hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged
end
