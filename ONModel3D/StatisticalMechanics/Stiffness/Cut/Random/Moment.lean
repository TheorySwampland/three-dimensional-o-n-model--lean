module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Crest
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Laplace
public import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The local slope of the random surface has a large exponential moment, uniformly
in the number of scales, continuity/scalar-variance/mass.md, (11). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset MeasureTheory

variable {J M r : ℕ} {x : Site} {ξ : Label J M → ℝ}

/-- The constant of the exponential moment. -/
def slopeCost : ℝ := Real.exp 1201 + 1458

theorem slopeCost_pos : 0 < slopeCost := by unfold slopeCost; positivity

theorem measurable_sup_nat {A B : Type*} [MeasurableSpace A] (s : Finset B) {f : B → A → ℕ}
    (hf : ∀ b, Measurable (f b)) : Measurable fun a => s.sup fun b => f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s _ ih =>
    simp only [Finset.sup_insert]
    exact (hf b).sup ih

theorem measurable_steep (x : Site) (r : ℕ) :
    Measurable fun ξ : Label J M → ℝ => steep ξ x r := by
  refine measurable_const.sup (measurable_sup_nat _ fun a => Nat.measurable_ceil.comp ?_)
  exact ((continuous_apply a).abs.div_const _).measurable

/-- The slope is controlled by one large parameter. -/
theorem exp_steep_le (ξ : Label J M → ℝ) (x : Site) (r : ℕ) :
    Real.exp (1201 * steep ξ x r) ≤ Real.exp 1201 +
      ∑ a ∈ seen J M x r, Real.exp (-(2402 * ((a.1 : ℕ) + 1))) * Real.exp (|ξ a| / (2 * width a)) := by
  have hn : 0 ≤ ∑ a ∈ seen J M x r,
      Real.exp (-(2402 * (((a.1 : ℕ) : ℝ) + 1))) * Real.exp (|ξ a| / (2 * width a)) :=
    Finset.sum_nonneg fun a _ => by positivity
  by_cases h1 : steep ξ x r = 1
  · rw [h1, Nat.cast_one, mul_one]
    exact le_add_of_nonneg_right hn
  have h2 : (seen J M x r).sup (fun a => ⌈|ξ a| / tame a⌉₊) = steep ξ x r ∧ 2 ≤ steep ξ x r := by
    unfold steep at h1 ⊢
    omega
  have hne : (seen J M x r).Nonempty := by
    refine Finset.ne_empty_iff_nonempty.mp fun he => ?_
    rw [he, Finset.sup_empty, Nat.bot_eq_zero] at h2
    omega
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hne fun a => ⌈|ξ a| / tame a⌉₊
  rw [h2.1] at he
  let q := |ξ a| / tame a
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) (tame_pos a).le
  have hq1 : 1 < q := by
    have h3 : 1 < ⌈q⌉₊ := he ▸ h2.2
    exact_mod_cast Nat.lt_ceil.mp h3
  have hk : (steep ξ x r : ℝ) ≤ 2 * q := by
    have := Nat.ceil_lt_add_one hq0
    rw [he]
    change (⌈q⌉₊ : ℝ) ≤ _
    linarith only [this, hq1]
  have hξ : |ξ a| / (2 * width a) = 4804 * q * ((a.1 : ℕ) + 1) := by
    have h5 : |ξ a| = q * tame a := (div_mul_cancel₀ _ (tame_pos a).ne').symm
    have hw := width_pos a
    rw [h5, div_eq_iff (by positivity)]
    unfold tame width
    ring
  refine le_add_of_nonneg_of_le (Real.exp_nonneg _) (le_trans ?_ (Finset.single_le_sum
    (f := fun a : Label J M => Real.exp (-(2402 * (((a.1 : ℕ) : ℝ) + 1))) *
      Real.exp (|ξ a| / (2 * width a))) (fun a _ => by positivity) ha))
  rw [← Real.exp_add, hξ]
  refine Real.exp_le_exp.mpr ?_
  have hi : (0:ℝ) ≤ (a.1 : ℕ) := Nat.cast_nonneg _
  nlinarith only [hk, hq1, hi, mul_nonneg hi (sub_nonneg.mpr hq1.le)]

theorem integrable_steep (x : Site) (r : ℕ) :
    Integrable (fun ξ : Label J M → ℝ => Real.exp (1201 * steep ξ x r)) (noise width) := by
  have := isProbabilityMeasure_noise (s := width (J := J) (M := M)) width_pos
  refine Integrable.mono' ((integrable_const (Real.exp 1201)).add (integrable_finsetSum
    (seen J M x r) fun a _ => (integrable_exp_noise width_pos a).const_mul
      (Real.exp (-(2402 * (((a.1 : ℕ) : ℝ) + 1)))))) ?_ (ae_of_all _ fun ξ => ?_)
  · exact (Real.measurable_exp.comp ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp
      (measurable_steep x r) |>.const_mul _)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact exp_steep_le ξ x r

theorem card_seen_le (i : Fin (J + 1)) (x : Site) (r : ℕ) :
    (univ.filter fun u : ↥(box (2 * M)) => u.val ∈ cell (fun k => x k / mesh i) (r + 1)).card ≤
      (2 * r + 3) ^ 3 :=
  (card_filter_le Subtype.val_injective _).trans_eq (by rw [card_cell]; ring)

/-- The exponential moment of the slope. -/
theorem integral_steep_le (j : ℕ) (x : Site) :
    ∫ ξ : Label J M → ℝ, Real.exp (1201 * steep ξ x (2 * 2 ^ j + 1)) ∂noise width ≤
      slopeCost * (2 ^ j) ^ 3 := by
  have := isProbabilityMeasure_noise (s := width (J := J) (M := M)) width_pos
  let r := 2 * 2 ^ j + 1
  let e (i : ℕ) : ℝ := Real.exp (-(2402 * ((i : ℝ) + 1)))
  have hi (a : Label J M) := (integrable_exp_noise width_pos a).const_mul (e a.1)
  have h2 : ∑ a ∈ seen J M x r, 2 * e a.1 ≤ 1458 * (2 ^ j) ^ 3 := by
    have hc : ((2 * r + 3 : ℕ) : ℝ) ^ 3 ≤ 729 * (2 ^ j) ^ 3 := by
      have h1 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (b := 9 * 2 ^ j) ?_ 3).trans_eq (by ring)
      push_cast [r]
      linarith only [h1]
    have he (i : ℕ) : e i ≤ 1 / 2 * (1 / 2) ^ i := by
      rw [← pow_succ', one_div, inv_pow, ← Real.exp_log (show (0:ℝ) < (2 ^ (i + 1))⁻¹ by positivity)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_inv, Real.log_pow]
      have h2 := Real.log_two_lt_d9
      have h3 : (0:ℝ) ≤ i := Nat.cast_nonneg i
      push_cast
      nlinarith only [h2, h3, mul_nonneg h3 (sub_nonneg.mpr h2.le)]
    rw [seen, Finset.sum_filter, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (g := fun i : Fin (J + 1) => 729 * (2 ^ j) ^ 3 * (1 / 2) ^ (i : ℕ))
      fun i _ => ?_).trans ?_
    · rw [← Finset.sum_filter]
      refine (Finset.sum_const (2 * e i)).trans_le ?_
      rw [nsmul_eq_mul]
      have h3 : ((univ.filter fun u : ↥(box (2 * M)) =>
          u.val ∈ cell (fun k => x k / mesh i) (r + 1)).card : ℝ) ≤ 729 * (2 ^ j) ^ 3 :=
        le_trans (by exact_mod_cast card_seen_le i x r) hc
      refine (mul_le_mul h3 (mul_le_mul_of_nonneg_left (he i) zero_le_two) (by positivity)
        (by positivity)).trans_eq ?_
      ring
    · rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ i)]
      have h4 : ∑ i ∈ range (J + 1), (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le _
      have h5 : (0:ℝ) ≤ 729 * (2 ^ j) ^ 3 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h4 h5]
  refine (integral_mono (integrable_steep x r) ((integrable_const _).add
    (integrable_finsetSum _ fun a _ => hi a)) (exp_steep_le · x r)).trans ?_
  refine (integral_add (integrable_const _) (integrable_finsetSum (seen J M x r)
    fun a _ => hi a)).trans_le ?_
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun a _ => hi a]
  simp only [integral_const_mul, integral_exp_noise width_pos]
  have h6 : (1:ℝ) ≤ (2 ^ j) ^ 3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_nonneg 1201)
  simp only [mul_comm _ (2:ℝ)]
  unfold slopeCost
  linarith only [h2, h7]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
