module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.TiltOrder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Isolation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy
import Mathlib.Tactic.Ring

/-! Single mark and total costs for continuity/quenched.md, lines 51–56
and 72–74. The first moment of the number of occupied sites controls
the entropy cost averaged over the mark distribution. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [Fintype T] (P : Perturbation N) {s x B : ℝ}

theorem exists_bounds (x : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ v, |P.linear x v| ≤ B) ∧ (∀ j v, |P.mark j v| ≤ B) := by
  let L : C(Spin N,ℝ) := ⟨_,P.continuous_linear x⟩
  let W (j : Option (Fin 3)) : C(Spin N,ℝ) := ⟨_,P.continuous_mark j⟩
  have hw : 0 ≤ ∑ j, ‖W j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨‖L‖ + ∑ j, ‖W j‖,add_nonneg (norm_nonneg _) hw,fun v => ?_,fun j v => ?_⟩
  · exact (L.norm_coe_le_norm v).trans (le_add_of_nonneg_right hw)
  · have hj : ‖W j‖ ≤ ∑ k, ‖W k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (W k)) (Finset.mem_univ j)
    exact ((W j).norm_coe_le_norm v).trans (hj.trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem abs_score_update_le [DecidableEq T] (hmark : ∀ j v, |P.mark j v| ≤ B)
    (s x : ℝ) (a : T) (k : Option (Fin 3)) (ω : T → Option (Fin 3)) (η : T → Spin N) :
    |P.score s x (Function.update ω a k) η - P.score s x ω η| ≤ 2 * B := by
  rw [P.score_apply,P.score_apply,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Function.update_self,add_sub_add_left_eq_sub,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hmark _ _) (hmark _ _))
  · intro b _ hba
    rw [Function.update_of_ne hba,sub_self]

theorem abs_score_le (hlin : ∀ v, |P.linear x v| ≤ B)
    (hmark : ∀ j v, |P.mark j v| ≤ B) (hs : 0 ≤ s)
    (ω : T → Option (Fin 3)) (η : T → Spin N) :
    |P.score s x ω η| ≤ s * (Fintype.card T : ℝ) * B + (∑ a, nonemptyMark (ω a)) * B := by
  have hb (k : Option (Fin 3)) (v : Spin N) : |P.mark k v| ≤ nonemptyMark k * B := by
    cases k with
    | none => simp [nonemptyMark,P.mark_none]
    | some j => simpa [nonemptyMark] using hmark (some j) v
  rw [P.score_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, (s * B + nonemptyMark (ω a) * B) := by
      refine Finset.sum_le_sum fun a _ => (abs_add_le _ _).trans (add_le_add ?_ (hb _ _))
      rw [abs_mul,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hlin _) hs
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Finset.sum_mul]
      ring

variable [AddCommGroup T]

theorem sum_mass_mark_law_le (β : ℝ) (π : Site →+ T) (x : ℝ) (hs : 0 ≤ s)
    (hle : s * (∑ j, P.c j) ≤ 1) (hmark : ∀ j v, |P.mark j v| ≤ B) (a : T) (j : Fin 3)
    {F : (T → Spin N) → ℝ} (hF : Continuous F) (hF0 : ∀ η, 0 ≤ F η) :
    (∑ ω, mass s P.c ω * (if ω a = some j then ∫ η, F η ∂(P.law β π s x ω).toMeasure else 0)) ≤
      Real.exp (4 * B) * s * P.c j * ∑ ω, mass s P.c ω * ∫ η, F η ∂(P.law β π s x ω).toMeasure := by
  have h := sum_mass_mark_tilted_le (torusLaw N β π).toMeasure hs P.coeff hle a j
    (P.continuous_score s x) hF hF0 (P.abs_score_update_le hmark s x a (some j))
  rw [show 2 * (2 * B) = 4 * B by ring] at h
  exact h

theorem sum_mass_integral_le_logTilt (β : ℝ) (π : Site →+ T) (hs : 0 ≤ s)
    (hle : s * (∑ j, P.c j) ≤ 1) (hlin : ∀ v, |P.linear x v| ≤ B)
    (hmark : ∀ j v, |P.mark j v| ≤ B) {Y : (T → Spin N) → ℝ} (hY : Continuous Y) :
    (∑ ω, mass s P.c ω * ∫ η, Y η ∂(P.law β π s x ω).toMeasure) ≤
      Length.logTilt (torusLaw N β π).toMeasure Y +
        2 * s * (Fintype.card T : ℝ) * B * (1 + ∑ j, P.c j) := by
  let M (ω : T → Option (Fin 3)) := ∑ a, nonemptyMark (ω a)
  let L := Length.logTilt (torusLaw N β π).toMeasure Y
  let R := s * (Fintype.card T : ℝ) * B
  have hm : (∑ ω, mass s P.c ω * M ω) = (Fintype.card T : ℝ) * (s * ∑ j, P.c j) := by
    conv_lhs => simp only [M,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_mass_nonemptyMark,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ ∑ ω, mass s P.c ω * (L + 2 * (R + M ω * B)) := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_
        (mass_nonneg hs P.coeff hle ω)
      rw [P.law_toMeasure]
      exact integral_tilted_le_logTilt_add_two_mul (torusLaw N β π).toMeasure
        (P.continuous_score s x ω) hY (P.abs_score_le hlin hmark hs ω)
    _ = _ := by
      have he (ω : T → Option (Fin 3)) :
          mass s P.c ω * (L + 2 * (R + M ω * B)) =
            mass s P.c ω * (L + 2 * R) + mass s P.c ω * M ω * (2 * B) := by ring
      simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,sum_mass,hm]
      dsimp only [L,R]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
