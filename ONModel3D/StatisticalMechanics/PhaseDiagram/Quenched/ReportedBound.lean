module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SiteCost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Isolation
import Mathlib.Tactic.Ring

/-! Averaging the fixed-record estimate of continuity/quenched.md,
lines 42–49. The expected cost of the nonisolated marks is quadratic
in the sampling rate before division by the rate and the volume. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N)
  {s B : ℝ} {K : ℕ} {G : Spin N → ℝ} {F : Fin 3 → SpinConfiguration N → ℝ}

theorem quotient_le_of_reported (β : ℝ) (π : Site →+ T) (x : ℝ) (hs : Valid s P.c)
    (hs' : 0 < s) (D : T → Finset T) (hd : ∀ a, a ∉ D a) (hK : ∀ a, (D a).card ≤ K)
    (hB : 0 ≤ B) (hG : Continuous G) (hF : ∀ j, Continuous (F j))
    (h : ∀ ω : T → Option (Fin 3),
      Length.logTilt (torusLaw N β π).toMeasure (P.score s x ω) ≤
        (∫ η, reported π s G F ω η ∂(P.law β π s x ω).toMeasure) +
          B * ∑ a, nonisolatedMark D ω a) :
    P.quotient β π s x ≤ (∫ σ, G (σ 0) ∂(P.state β π hs x).toMeasure) +
      (∑ j, P.sample β π s x j (F j)) + B * K * s * (∑ j, P.c j) ^ 2 := by
  have hc : 0 < s * (Fintype.card T : ℝ) := mul_pos hs' (Nat.cast_pos.mpr Fintype.card_pos)
  have hn := sum_mass_sum_nonisolated_le_of_card hs.nonneg hs.coeff hs.total D hd
    Finset.univ (fun a _ => hK a)
  rw [Finset.card_univ] at hn
  rw [quotient, ← P.reported_mean β π x hs hs' hG hF]
  calc
    _ ≤ ((∑ ω, mass s P.c ω * ∫ η, reported π s G F ω η ∂(P.law β π s x ω).toMeasure) +
          B * ∑ ω, mass s P.c ω * ∑ a, nonisolatedMark D ω a) / (s * Fintype.card T) := by
      refine div_le_div_of_nonneg_right ?_ hc.le
      rw [pressureChange, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [mul_left_comm B, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h ω) (mass_nonneg hs.nonneg hs.coeff hs.total ω)
    _ ≤ _ := by
      rw [add_div]
      refine add_le_add le_rfl ((div_le_iff₀ hc).mpr ?_)
      exact (mul_le_mul_of_nonneg_left hn hB).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
