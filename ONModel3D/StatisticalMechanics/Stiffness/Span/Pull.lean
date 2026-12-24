module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Region
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Associate
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Word
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The change of a mean sign with the amplitude at another site. Relative to the
mean sign the logarithmic derivative is bounded by a constant for every
environment, by the Griffiths inequalities, and it is bounded by the truncated
two-point functions, continuity/sensitivity.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Local (single tension star word Free)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {β : ℝ} {a : Site → ℝ} {Λ : Finset Site} {v : Option (Finset Site)} {k y z : Site}

/-- The derivative of the mean sign at z in the amplitude at k. -/
def pull (β : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (k z : Site) : ℝ :=
  ∫ ω, sign (ω z) * tension β 0 v a k ω ∂(single β 0 v a).toMeasure -
    (∫ ω, sign (ω z) ∂(single β 0 v a).toMeasure) *
      ∫ ω, tension β 0 v a k ω ∂(single β 0 v a).toMeasure

/-- The strength of a neighbour in the tension. -/
def strand (β : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (k y : Site) : ℝ :=
  if Free v k ∨ Free v y then β * a y else 0

theorem tension_eq (β : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (k : Site) (ω : Site → Bool) :
    tension β 0 v a k ω = ∑ y ∈ adjacent k, strand β v a k y * word [k, y] ω := by
  rw [tension, ite_self, zero_add, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [strand, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  split_ifs <;> ring

theorem abs_tension_le (hβ : 0 ≤ β) (ha : ∀ z, a z ∈ Set.Icc (0:ℝ) 1) (v : Option (Finset Site))
    (k : Site) (ω : Site → Bool) : |tension β 0 v a k ω| ≤ 6 * β := by
  rw [tension, ite_self, zero_add, abs_mul, Frozen.sign_abs, one_mul, abs_mul, abs_of_nonneg hβ,
    mul_comm 6]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans ?_)) hβ
  · split_ifs
    · rw [abs_mul, Frozen.sign_abs, mul_one, abs_of_nonneg (ha y).1]
      exact (ha y).2
    · simp
  · rw [nsmul_eq_mul, mul_one]
    exact_mod_cast Directional.card_adjacent k

theorem dependsOn_tension (β : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (k : Site) :
    DependsOn (tension β 0 v a k) (star k : Set Site) := by
  intro ω ω' h
  rw [tension, tension, h k (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)),
    Finset.sum_congr rfl fun y hy => by
      rw [h y (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))]]

/-- The derivative in terms of the truncated two-point functions. -/
theorem abs_pull_le (hβ : 0 ≤ β) (ha : ∀ z, a z ∈ Set.Icc (0:ℝ) 1) (v : Option (Finset Site))
    (k z : Site) : |pull β v a k z| ≤ 6 * β * ∑ w ∈ star k, Color.covariance β 0 a z w := by
  have h := Cut.Sign.abs_single_cov_le (A := {z}) (D := star k) (B := 1) (C := 6 * β) hβ le_rfl
    (fun z => (ha z).1) v (F := fun ω => sign (ω z)) (G := tension β 0 v a k)
    (fun ω ω' h => congrArg sign (h z (by simp))) (fun ω => (Frozen.sign_abs _).le)
    (dependsOn_tension β v a k) (abs_tension_le hβ ha v k)
  rwa [one_mul, Finset.sum_singleton] at h

theorem integral_word (l : List Site) (h : ∀ ω, word l ω = sign (ω z)) :
    ∫ ω, word l ω ∂(single β 0 v a).toMeasure = ∫ ω, sign (ω z) ∂(single β 0 v a).toMeasure :=
  integral_congr_ae (ae_of_all _ h)

/-- A bond of the tension, by the Griffiths inequalities. -/
theorem strand_word_le (hβ : 0 ≤ β) (ha : ∀ z, a z ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ adjacent k)
    (hf : k ∈ Λ ∨ y ∈ Λ) (z : Site) : a k * a y * Real.tanh β *
      ∫ ω, word [z, k, y] ω ∂(single β 0 (some Λ) a).toMeasure ≤
        ∫ ω, sign (ω z) ∂(single β 0 (some Λ) a).toMeasure := by
  have h0 := fun z => (ha z).1
  have e (ω : Site → Bool) : word [k, y] ω = sign (ω k) * sign (ω y) := by simp [word]
  have h1 : Real.tanh (β * (a k * a y)) ≤ ∫ ω, word [k, y] ω ∂(single β 0 (some Λ) a).toMeasure := by
    simp only [e]
    have hc : Continuous fun ω : Site → Bool => sign (ω k) * sign (ω y) :=
      (Frozen.continuous_sign k).mul (Frozen.continuous_sign y)
    rw [Local.integral_some _ _ _ _ hc]
    rcases hf with h | h
    · exact tanh_le_plusBox hβ h0 hy h
    · have h2 := tanh_le_plusBox hβ h0 (Directional.adjacent_symm hy) h
      rw [mul_comm (a y)] at h2
      simpa only [mul_comm (sign _) (sign _)] using h2
  have h2 := (Color.mul_tanh_le hβ (t := a k * a y) ⟨mul_nonneg (h0 k) (h0 y),
    (mul_le_of_le_one_right (h0 k) (ha y).2).trans (ha k).2⟩).trans h1
  have h3 := Local.integral_word_nonneg hβ (s := 0) le_rfl h0 (some Λ) [z, k, y]
  have h4 := Local.cov_word_nonneg hβ (s := 0) le_rfl h0 (some Λ) [k, y] [z, k, y]
  have h5 : ∫ ω, word [k, y] ω * word [z, k, y] ω ∂(single β 0 (some Λ) a).toMeasure =
      ∫ ω, sign (ω z) ∂(single β 0 (some Λ) a).toMeasure := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hs (b : Bool) : sign b * sign b = 1 := by rw [← sq, Color.sign_sq]
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc _ = sign (ω z) * (sign (ω k) * sign (ω k)) * (sign (ω y) * sign (ω y)) := by ring
      _ = _ := by rw [hs, hs, mul_one, mul_one]
  rw [h5] at h4
  exact (mul_le_mul_of_nonneg_right h2 h3).trans (sub_nonneg.mp h4)

/-- The constant of the logarithmic derivatives. -/
def rigidity (β : ℝ) : ℝ := 6 * (β / Real.tanh β)

theorem tanh_pos (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

theorem tanh_le_one (β : ℝ) : Real.tanh β ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos β)]
  exact (Real.sinh_lt_cosh β).le

theorem le_rigidity (hβ : 0 < β) : 6 * β ≤ rigidity β :=
  mul_le_mul_of_nonneg_left (le_div_self hβ.le (tanh_pos hβ) (tanh_le_one β)) (by norm_num)

/-- The logarithmic derivative is bounded for every environment. -/
theorem pull_le (hβ : 0 < β) (ha : ∀ z, a z ∈ Set.Icc (0:ℝ) 1) (Λ : Finset Site) (k z : Site) :
    a k * pull β (some Λ) a k z ≤
      rigidity β * ∫ ω, sign (ω z) ∂(single β 0 (some Λ) a).toMeasure := by
  have h0 := fun z => (ha z).1
  let P := (single β 0 (some Λ) a).toMeasure
  let m := ∫ ω, sign (ω z) ∂P
  have hw (l : List Site) : Integrable (word l) P :=
    Frozen.integral_test _ (Local.continuous_word l)
  have ez (ω : Site → Bool) : word [z] ω = sign (ω z) := by simp [word]
  have hm : 0 ≤ m := by
    have h := Local.integral_word_nonneg hβ.le (s := 0) le_rfl h0 (some Λ) [z]
    rwa [integral_word [z] ez] at h
  have e1 : ∫ ω, sign (ω z) * tension β 0 (some Λ) a k ω ∂P =
      ∑ y ∈ adjacent k, strand β (some Λ) a k y * ∫ ω, word [z, k, y] ω ∂P := by
    have e (ω : Site → Bool) : sign (ω z) * tension β 0 (some Λ) a k ω =
        ∑ y ∈ adjacent k, strand β (some Λ) a k y * word [z, k, y] ω := by
      rw [tension_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
    simp only [e]
    rw [integral_finsetSum _ fun y _ => (hw _).const_mul _]
    simp only [integral_const_mul]
  have e2 : 0 ≤ ∫ ω, tension β 0 (some Λ) a k ω ∂P := by
    simp only [tension_eq]
    rw [integral_finsetSum _ fun y _ => (hw _).const_mul _]
    refine Finset.sum_nonneg fun y _ => ?_
    rw [integral_const_mul]
    refine mul_nonneg ?_ (Local.integral_word_nonneg hβ.le le_rfl h0 _ _)
    rw [strand]
    exact ite_nonneg (mul_nonneg hβ.le (h0 y)) le_rfl
  have h1 : pull β (some Λ) a k z ≤
      ∑ y ∈ adjacent k, strand β (some Λ) a k y * ∫ ω, word [z, k, y] ω ∂P := by
    rw [← e1]
    exact sub_le_self _ (mul_nonneg hm e2)
  refine (mul_le_mul_of_nonneg_left h1 (h0 k)).trans ?_
  rw [Finset.mul_sum]
  have ht := tanh_pos hβ
  have h2 (y) (hy : y ∈ adjacent k) : a k * (strand β (some Λ) a k y *
      ∫ ω, word [z, k, y] ω ∂P) ≤ β / Real.tanh β * m := by
    rw [strand]
    split_ifs with hf
    · have h3 := strand_word_le hβ.le ha hy (by simpa only [Local.free_some] using hf) z
      have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg hβ.le ht.le)
      refine le_trans (le_of_eq ?_) h4
      have h5 := ht.ne'
      field_simp
      rfl
    · rw [zero_mul, mul_zero]
      positivity
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul, rigidity, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Directional.card_adjacent k) (by positivity)

theorem pull_nonneg (hβ : 0 ≤ β) (ha : ∀ z, 0 ≤ a z) (v : Option (Finset Site)) (k z : Site) :
    0 ≤ pull β v a k z := by
  let P := (single β 0 v a).toMeasure
  have hw (l : List Site) : Integrable (word l) P :=
    Frozen.integral_test _ (Local.continuous_word l)
  have hw2 (l m : List Site) : Integrable (fun ω => word l ω * word m ω) P :=
    Frozen.integral_test _ ((Local.continuous_word l).mul (Local.continuous_word m))
  have ez (ω : Site → Bool) : sign (ω z) = word [z] ω := by simp [word]
  have e : pull β v a k z = ∑ y ∈ adjacent k, strand β v a k y *
      (∫ ω, word [z] ω * word [k, y] ω ∂P - (∫ ω, word [z] ω ∂P) * ∫ ω, word [k, y] ω ∂P) := by
    simp only [pull, tension_eq, ez, Finset.mul_sum, mul_left_comm (word [z] _)]
    rw [integral_finsetSum _ fun y _ => (hw2 _ _).const_mul _,
      integral_finsetSum _ fun y _ => (hw _).const_mul _, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [integral_const_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (Local.cov_word_nonneg hβ le_rfl ha v [z] [k, y])
  rw [strand]
  exact ite_nonneg (mul_nonneg hβ (ha y)) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
