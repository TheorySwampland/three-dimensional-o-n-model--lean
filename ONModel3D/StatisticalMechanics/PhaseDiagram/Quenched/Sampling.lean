module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.State
import Mathlib.Tactic.Ring

/-! Removing the sampling bias of a mark at the origin, as in
continuity/quenched.md, lines 82–88. Translation invariance spreads
the mark over a finite window, then the count estimate applies even
when the spin reading depends on all of the marks. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  (P : Perturbation N) {A : Finset T} {s B D : ℝ}

private theorem abs_integral_le {Ω : Type*} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}
    {F : Ω → ℝ} (hb : ∀ η, |F η| ≤ B) :
    |∫ η, F η ∂ρ.toMeasure| ≤ B := by
  have hn : ∀ᵐ η ∂ρ.toMeasure, ‖F η‖ ≤ B :=
    ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact hb η
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hn

theorem abs_sampling_le (β : ℝ) (π : Site →+ T) (x : ℝ) (hs : Valid s P.c) (hs' : 0 < s)
    (hA : A.Nonempty) (j : Fin 3) {F : PeriodicConfig N T → ℝ} (hF : Continuous F)
    (hB : ∀ η, |F η| ≤ B) (hD : ∀ t ∈ A, ∀ η, |F (torusShift t η) - F η| ≤ D) :
    |(∑ ω, mass s P.c ω * (if ω 0 = some j then ∫ η, F η ∂(P.law β π s x ω).toMeasure
      else 0)) / s - P.c j * ∫ η, F η ∂(P.mixture β π hs x).toMeasure| ≤
      P.c j * D + Real.sqrt (P.c j / (s * A.card)) * B := by
  let U (ω : T → Option (Fin 3)) := ∫ η, F η ∂(P.law β π s x ω).toMeasure
  let H (t : T) (ω : T → Option (Fin 3)) :=
    ∫ η, F (torusShift t η) ∂(P.law β π s x ω).toMeasure
  let k (t : T) (ω : T → Option (Fin 3)) : ℝ := if ω t = some j then 1 else 0
  let L := ∑ ω, mass s P.c ω * (if ω 0 = some j then U ω else 0)
  let R := ∑ ω, mass s P.c ω * (count A j ω / (s * A.card) * U ω)
  have hn (ω : T → Option (Fin 3)) := mass_nonneg hs.nonneg hs.coeff hs.total ω
  have hcard : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hsc := mul_pos hs' hcard
  have hshift (t : T) : L = ∑ ω, mass s P.c ω * (k t ω * H t ω) := by
    have h := P.joint_shift β π s x t (fun ω η => k 0 ω * F η)
      (fun ω => hF.const_mul (k 0 ω))
    simp only [integral_const_mul] at h
    simpa only [k, markShift, add_zero, ite_mul, one_mul, zero_mul, H, L, U] using h.symm
  have hl : L / s * (s * A.card) =
      ∑ ω, mass s P.c ω * ∑ t ∈ A, k t ω * H t ω := by
    calc
      _ = ∑ _t ∈ A, L := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hs'.ne', mul_comm]
      _ = ∑ t ∈ A, ∑ ω, mass s P.c ω * (k t ω * H t ω) :=
        Finset.sum_congr rfl fun t _ => hshift t
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hr : R * (s * A.card) = ∑ ω, mass s P.c ω * (count A j ω * U ω) := by
    unfold R
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, mul_right_comm (_ / _), div_mul_cancel₀ _ hsc.ne']
  have herr (ω) :
      |(∑ t ∈ A, k t ω * H t ω) - count A j ω * U ω| ≤ count A j ω * D := by
    change |(∑ t ∈ A, k t ω * H t ω) - (∑ t ∈ A, k t ω) * U ω| ≤ (∑ t ∈ A, k t ω) * D
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    have hk : 0 ≤ k t ω := by unfold k; split <;> simp
    rw [← mul_sub, abs_mul, abs_of_nonneg hk]
    apply mul_le_mul_of_nonneg_left _ hk
    have hc : Continuous (fun η => F (torusShift t η)) := hF.comp (continuous_torusShift N t)
    unfold H U
    rw [← integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hF.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact abs_integral_le (hD t ht)
  have h₁ : |L / s - R| ≤ P.c j * D := by
    apply le_of_mul_le_mul_right _ hsc
    rw [← abs_of_pos hsc, ← abs_mul, abs_of_pos hsc, sub_mul, hl, hr, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ ω, mass s P.c ω * (count A j ω * D) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hn ω)]
        exact mul_le_mul_of_nonneg_left (herr ω) (hn ω)
      _ = _ := by
        simp only [← mul_assoc, ← Finset.sum_mul, sum_mass_count]
        ring
  rw [P.integral_mixture β π hs x hF]
  refine (abs_sub_le _ R _).trans (add_le_add h₁ ?_)
  exact abs_sum_mass_count_mul_sub_le hs' hs.coeff hs.total hA j U
    (fun ω => abs_integral_le (ρ := P.law β π s x ω) hB)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
