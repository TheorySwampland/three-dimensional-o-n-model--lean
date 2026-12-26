module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Coefficient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two entropy tests bound the entire small-count contribution without
conditioning the tilted law on any angular variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph N V E) {s t b B K : ℝ}

theorem short_eq (a : E → ℝ) (hs : 0 < s) (hb : 0 < b) (hK : s*K ≤ 1)
    {ω : Snapshot N V E} (hq : Flow.Bounded K ω.1)
    (hT : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    ∑ i, short G a b s ω i =
      reading G s true (coefficient G a b s true) ω +
      reading G s false (coefficient G a b s false) ω := by
  rw [reading, reading, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [short, coefficient_record G a hs hb hK hq hT, coefficient_record G a hs hb hK hq hT]
  split
  · simp only [deviation_eq, Bool.false_eq_true, ↓reduceIte]
    ring
  simp

theorem short_le {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν] (a : E → ℝ)
    (he : Shift.Entropy ν (G.snap s) (B*t^2)) (hs : 0 < s)
    (ht : 0 < t) (hy : t * √s < 1/4) (hb : 0 < b) (hK : 0 ≤ K) (hK' : s*K ≤ 1)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
    (hT : ∀ᵐ ω ∂ν, ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    Integrable (fun ω => ∑ i, short G a b s ω i) ν ∧
    (∫ ω, ∑ i, short G a b s ω i ∂ν) ≤
      8/b * (3*B + 64 * (Fintype.card (Side E) : ℝ)) * t / √s := by
  have hi (k) := integrable_reading G hs hK hq hT k (measurable_coefficient G a b hs k)
    (coefficient_bound G a hb s k)
  have hl (k) := reading_le G he hs ht hy hK hq hT k (by positivity : 0 < 4/b)
    (measurable_coefficient G a b hs k) (coefficient_bound G a hb s k)
  have hz : (fun ω => ∑ i, short G a b s ω i) =ᵐ[ν] fun ω =>
      reading G s true (coefficient G a b s true) ω +
      reading G s false (coefficient G a b s false) ω := by
    filter_upwards [hq,hT] with ω hq' hT' using short_eq G a hs hb hK' hq' hT'
  refine ⟨((hi true).fun_add (hi false)).congr hz.symm,?_⟩
  rw [integral_congr_ae hz, integral_add (hi true) (hi false)]
  exact (add_le_add (hl true) (hl false)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
