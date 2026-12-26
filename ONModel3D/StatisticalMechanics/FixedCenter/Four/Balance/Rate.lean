module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Integrable
import Mathlib.Tactic

/-! Apply the single-node entropy estimate at every left endpoint, then
sum it against the uniform mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset
open Leaf (Side)

def price (E : Type) [Fintype E] (b B t : ℝ) :=
  16/b * (3*B + 64 * (Fintype.card (Side E) : ℝ)) * t / √b +
    3 * (Fintype.card (Side E) : ℝ) * Real.exp (-(1 / (2*√b)))

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R B t : ℝ} {n : ℕ} {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
    (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    (h : Support K R ν) (hn : 0 < n) (he : Shift.Entropy ν (G.law (2*n) (Ito.size b n)) (B*t^2))
    (ht : 0 < t) (hy : t * √b < 1/4) (hB : 0 ≤ B)

include w h hn he ht hy hB

theorem rate_one {j : Fin (2*n)} (hj : j ∈ Ito.later n) :
    Integrable (rateAt G a b j) ν ∧
      (∫ ω, rateAt G a b j ω ∂ν) + (∫ ω, charge G a b j.val ω ∂ν)/16384 ≤ price E b B t := by
  have hm := (continuous_snapshot (N := N) (V := V) (E := E) (m := 2*n)
    j.val).measurable.aemeasurable (μ := ν)
  have : IsProbabilityMeasure (ν.map (snapshot j.val)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hs := (Ito.time_mem w.hb hn hj).1
  obtain ⟨hq,hx⟩ := h.pushed j.isLt.le
  obtain ⟨hi,hc⟩ := w.integrable G a hs hq hx
  have hu := w.uniform_rate G a (entropy_snapshot G w.hb hn j.isLt.le he) hs ht hy hB hq hx
  rw [integral_map hm hi.aestronglyMeasurable,integral_map hm hc.aestronglyMeasurable] at hu
  exact ⟨hi.comp_aemeasurable hm,hu⟩

theorem rate_sum :
    Integrable (drift G a b) ν ∧
      (∫ ω, drift G a b ω ∂ν) + (∫ ω, total G a b ω ∂ν)/16384 ≤ (n : ℝ) * price E b B t := by
  have hr (j) (hj : j ∈ Ito.later n) := rate_one w G a h hn he ht hy hB hj
  have hc (j) (hj : j ∈ Ito.later n) :=
    integrable_charge w G a h j.isLt.le (Ito.time_mem w.hb hn hj).1
  refine ⟨integrable_finsetSum _ fun j hj => (hr j hj).1,?_⟩
  unfold drift total
  rw [integral_finsetSum _ (fun j hj => (hr j hj).1),integral_finsetSum _ hc, sum_div,
    ← sum_add_distrib]
  exact (sum_le_sum fun j hj => (hr j hj).2).trans_eq (by simp [Ito.later_card])

theorem rate_integral :
    Ito.size b n * (∫ ω, drift G a b ω ∂ν) +
      Ito.size b n * (∫ ω, total G a b ω ∂ν)/16384 ≤ b/2 * price E b B t := by
  have hx := mul_le_mul_of_nonneg_left (rate_sum w G a h hn he ht hy hB).2
    (Ito.size_pos w.hb hn).le
  rw [← Ito.time_first b hn,Ito.time]
  exact (le_of_eq (by ring)).trans (hx.trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
