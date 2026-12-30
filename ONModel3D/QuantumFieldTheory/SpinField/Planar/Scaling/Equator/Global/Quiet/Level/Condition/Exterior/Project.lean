module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Change.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Reading
import Mathlib.Tactic.Linarith

/-! Project a full likelihood onto a smaller observation. Integrating
the labels private to the exterior first leaves exactly the common
labels. The exterior multiplier is the same before and after projection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory Finset StatisticalMechanics
open Equator.Window.Ramp
open White (base same Sample)
open Budget.Centered (Reading Reads odds odds_add measurable_odds private_average)
open Equator.Window.Ramp.Dual (Density Uses)
open scoped ENNReal

variable {μ ν : Channel.State} {X : ℝ} {A B C : Finset Label} {f g v : Sample → ℝ}

/-- Convert the nonnegative integral formula to the one for real tests. -/
theorem as_density (h : Reading μ X A f) : Density same base (White.law μ X) A f where
  meas := h.meas
  use := h.uses
  finite := h.finite
  formula F hF hu := by
    have hm : Measurable (fun p => odds (f p)) := measurable_odds.comp h.meas
    have he : (White.law μ X).map F = (base.withDensity (fun p => odds (f p))).map F := by
      ext s hs
      let G := (F ⁻¹' s).indicator (1 : Sample → ℝ≥0∞)
      have hg : Measurable G := measurable_const.indicator (hF hs)
      have ho : Reads A G := by
        intro p q he
        have hiff : p ∈ F ⁻¹' s ↔ q ∈ F ⁻¹' s := by
          simp only [Set.mem_preimage,hu p q he]
        by_cases hp : p ∈ F ⁻¹' s
        · simp [G,hp,hiff.mp hp]
        · simp [G,hp,mt hiff.mpr hp]
      rw [Measure.map_apply hF hs,Measure.map_apply hF hs,
        ← lintegral_indicator_one (hF hs),← lintegral_indicator_one (hF hs),
        h.change G hg ho,lintegral_withDensity_eq_lintegral_mul _ hm hg]
      exact lintegral_congr fun _ => mul_comm _ _
    have hi (ρ : Measure Sample) : (∫ p, F p ∂ρ) = ∫ x, x ∂ρ.map F :=
      (integral_map (μ := ρ) (f := fun x : ℝ => x) hF.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [hi,he,← hi,integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [odds,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul,mul_comm]

theorem project (h : Reading ν X B f) (hg : Reading ν X C g) (he : A ∩ B = C)
    (hv : Measurable v) (hu : Uses same A v)
    (hi : Integrable v (White.law μ X)) (hj : Integrable g (White.law μ X))
    (hh : ∀ t : Sample → ℝ≥0∞, Measurable t → Reads A t →
      (∫⁻ p, t p ∂White.law μ X) = ∫⁻ p, t p * odds (v p + f p) ∂base) :
    Density same base (White.law μ X) A (fun p => v p + g p) := by
  have hca : C ⊆ A := he ▸ inter_subset_left
  have hcb : C ⊆ B := he ▸ inter_subset_right
  refine as_density ⟨hv.add hg.meas,fun x y e => congrArg₂ (· + ·) (hu x y e)
    (hg.uses.mono hca x y e),hi.add hj,?_⟩
  intro t ht ht'
  let F := fun p => t p * odds (v p)
  have hf : Measurable F := ht.mul (measurable_odds.comp hv)
  have hr : Reads A F := fun x y e => congrArg₂ (· * ·) (ht' x y e) (congrArg odds (hu x y e))
  obtain ⟨G,hG,hc,hm⟩ := private_average B hf hr
  rw [he] at hc
  rw [hh _ ht ht']
  simp only [odds_add,← mul_assoc]
  exact (hm _ (measurable_odds.comp h.meas) h.odds_on).trans
    ((h.change G hG (hc.mono hcb)).symm.trans ((hg.change G hG hc).trans
      (hm _ (measurable_odds.comp hg.meas) (hg.odds_on.mono hcb)).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
