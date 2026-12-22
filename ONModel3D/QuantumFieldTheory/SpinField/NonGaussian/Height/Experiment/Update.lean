module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Prior

/-! Average the new retain factor at a fixed completed word. The old
weight stays outside this integral. Both expressions then have the
same probability law for the remaining coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open MeasureTheory Wave Budget Bridge
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A δ r : ℝ} {k₀ k J N n : ℕ} {s : Segment}
    {L M : List Segment} {I : Type} {loc : I → Site} {b : I} {w : List I}

def chance (loc : I → Site) (K A δ r : ℝ) (k₀ k : ℕ) (l : List Segment)
    (s : Segment) (ω : Table) (b : I) (w : List I) : ℝ≥0∞ :=
  Trial.keepChance (reserve r s) (fun v => Normal.law (fresh loc K A δ k₀ k l s ω v b)) w

theorem one_update (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ r) (ω : Table) :
    let E := events loc K A δ k₀ k (L ++ s::M)
    (∫⁻ c, weight r (L ++ [s]) E b w (Function.update ω s.v c) ∂Normal.law) =
      weight r L E b w ω * chance loc K A δ r k₀ k (L ++ s::M) s ω b w := by
  intro E
  let S := fresh loc K A δ k₀ k (L ++ s::M) s ω w b
  have hs : MeasurableSet S := measurable_fresh ..
  have he (c : Coeff) : weight r (L ++ [s]) E b w (Function.update ω s.v c) =
      weight r L E b w ω * retain (ENNReal.ofReal (reserve r s)) (c ∈ S) := by
    rw [show weight r (L ++ [s]) E b w (Function.update ω s.v c) =
      weight r L E b w (Function.update ω s.v c) *
        retain (ENNReal.ofReal (reserve r s)) (c ∈ S) by
        simp only [weight,List.map_append,List.prod_append,List.map_cons,List.map_nil,
          List.prod_cons,List.prod_nil,mul_one]; rfl]
    exact congrArg (· * retain (ENNReal.ofReal (reserve r s)) (c ∈ S))
      (prior_update hL hk₀ hk le_rfl ω c)
  simp_rw [he]
  have hle := ((hL.valid s (by simp)).lt hk₀ hk).le
  rw [lintegral_const_mul _ (measurable_retain hs _),average_factor hs
    (reserve_pos r s).le (reserve_le_one hr hle)]
  rfl

theorem update_integral (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ r) :
    let E := events loc K A δ k₀ k (L ++ s::M)
    (∫⁻ ω, weight r (L ++ [s]) E b w ω ∂law) =
      ∫⁻ ω, weight r L E b w ω * chance loc K A δ r k₀ k (L ++ s::M) s ω b w ∂law := by
  intro E
  have hm : Measurable (weight r (L ++ [s]) E b w) :=
    measurable_weight fun t _ => measurable_events ..
  rw [refresh s.v hm]
  exact lintegral_congr fun ω => one_update hL hk₀ hk hr ω

theorem measurable_update (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ r) :
    Measurable fun ω => weight r L (events loc K A δ k₀ k (L ++ s::M)) b w ω *
      chance loc K A δ r k₀ k (L ++ s::M) s ω b w := by
  let E := events loc K A δ k₀ k (L ++ s::M)
  have hm : Measurable (weight r (L ++ [s]) E b w) :=
    measurable_weight fun t _ => measurable_events ..
  simp_rw [← one_update hL hk₀ hk hr]
  exact (hm.comp (measurable_replaceAt s.v)).lintegral_prod_right'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
