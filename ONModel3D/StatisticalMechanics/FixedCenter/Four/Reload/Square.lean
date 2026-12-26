module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Cauchy
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Sum
import Mathlib.Tactic

/-! A second-moment estimate with a factor independent of mesh
parameters and of the selection probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem factor_pos (G : Graph N V E) (C B : ℝ) : 0 < factor G C B := by
  unfold factor
  positivity

theorem law_ac (hd : Fill.Degree G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ρ : World N V E m → ℝ) :
    law G m Δ C R π ρ ≪ G.law m Δ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have h := uncharged hd hC hκ hp (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA, h0, mul_zero, ← lintegral_map (measurable_one.indicator hA)
    (measurable_out G m), lintegral_indicator_one hA, Measure.map_apply (measurable_out G m) hA]
    at h
  rw [law, Measure.map_apply (measurable_out G m) hA]
  exact withDensity_absolutelyContinuous _ _ (nonpos_iff_eq_zero.mp h)

theorem square (hd : Fill.Degree G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ht : Tilt (G.law m Δ) ρ B) {F : World N V E m → ℝ} (hm : Measurable F)
    (hi : Integrable (fun x => F x ^ 2) (G.law m Δ)) :
    Integrable F (law G m Δ C R π ρ) ∧
    (∫ x, |F x| ∂law G m Δ C R π ρ) ≤
      factor G C B * Real.sqrt (∫ x, F x ^ 2 ∂G.law m Δ) := by
  let A := (1 + Real.exp (Fill.cost G.β * (1+C))) ^ Fintype.card E
  have hA : 0 ≤ A := by unfold A; positivity
  have hm' : Measurable fun x => ENNReal.ofReal (F x ^ 2) :=
    (hm.pow_const 2).ennreal_ofReal
  have hu := uncharged hd hC hκ hp hm'
  have hi0 : 0 ≤ ∫ x, F x ^ 2 ∂G.law m Δ := integral_nonneg fun _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul hA] at hu
  have ho : Measurable fun z : Sample N V E m => F (out G z) := hm.comp (measurable_out G m)
  obtain ⟨h2,hb⟩ := of_lintegral_le (ho.pow_const 2) (fun _ => sq_nonneg _)
    (mul_nonneg hA hi0) hu
  obtain ⟨h1,h⟩ := (ht.pullback (first_preserving G hC hκ hp)).square ho h2
  unfold law
  rw [integrable_map_measure hm.aestronglyMeasurable (measurable_out G m).aemeasurable,
    integral_map (measurable_out G m).aemeasurable hm.abs.aestronglyMeasurable]
  refine ⟨h1, (h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _))).trans_eq ?_⟩
  rw [Real.sqrt_mul hA, ← mul_assoc]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
