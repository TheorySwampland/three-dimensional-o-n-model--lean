module

public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Row
public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Weight
public import ONModel3D.StatisticalMechanics.ExternalField.Statement

/-! Exponential decay of the free component in a field bounded below, uniform
in the region. This component dominates the covariances of all others. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open LeeYang

namespace Decay

variable {N : ℕ+} {β κ : ℝ} {a e : Fin N} {Λ : Finset Site} {w A : Profile N}

/-- The free two-point function of a region. -/
noncomputable abbrev regionPair (a : Fin N) (β : ℝ) (Λ : Finset Site) (w A : Profile N)
    (x y : ↥Λ) : ℝ :=
  pair a (tail (Λ := Λ)) head (fun _ => β) (fun x => w x.val) (fun x => A x.val) x y

theorem absorb {S s : ℝ} (hκ : 0 < κ) (hS : 0 ≤ S) (hs : 12 * s ≤ κ)
    (h : κ * S ≤ 1 + s * (6 * S)) : S ≤ 2 / κ := by
  have := mul_le_mul_of_nonneg_right hs hS
  rw [le_div_iff₀ hκ]
  linarith

theorem bond_sum_le (hβ : 0 ≤ β) {s : ℝ} (hs : 0 ≤ s) {f K : ↥Λ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hK : ∀ x, 0 ≤ K x) (hg : ∀ b : Internal Λ, |f (tail b) - f (head b)| ≤ s * f (tail b) ∧
      |f (tail b) - f (head b)| ≤ s * f (head b)) :
    ∑ b : Internal Λ, β * |f (tail b) - f (head b)| * (K (tail b) + K (head b)) ≤
      β * s * (6 * ∑ x, f x * K x) := by
  have hp (x) : 0 ≤ f x * K x := mul_nonneg (hf x) (hK x)
  have h₁ (b : Internal Λ) : β * |f (tail b) - f (head b)| * (K (tail b) + K (head b)) ≤
      β * s * (f (tail b) * K (tail b) + f (head b) * K (head b)) := by
    have g₁ := mul_le_mul_of_nonneg_right (hg b).1 (hK (tail b))
    have g₂ := mul_le_mul_of_nonneg_right (hg b).2 (hK (head b))
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    linarith
  refine (Finset.sum_le_sum fun b _ => h₁ b).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hβ hs)
  linarith [sum_tail_le hp, sum_head_le hp]

theorem mass_sum_le {f K m : ↥Λ → ℝ} (hf : ∀ x, 0 ≤ f x) (hK : ∀ x, 0 ≤ K x)
    (hm : ∀ x, κ ≤ m x) : κ * ∑ x, f x * K x ≤ ∑ x, f x * (m x * K x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm x) (hK x)) (hf x)

theorem weighted_row_le (hβ : 0 ≤ β) (hκ : 0 < κ) (hae : a ≠ e) (h : Admissible a e κ w A)
    {r : ℝ} (hr : 0 ≤ r) (hs : 12 * (β * (Real.exp r - 1)) ≤ κ) (y : ↥Λ) :
    ∑ x : ↥Λ, weightAt r y.val x * regionPair a β Λ w A x y ≤ 2 / κ := by
  classical
  have hf (x : ↥Λ) : 0 ≤ weightAt r y.val x := (Real.exp_pos _).le
  have hK (x : ↥Λ) : 0 ≤ regionPair a β Λ w A x y :=
    pair_nonneg (u := tail (Λ := Λ)) (v := head) (J := fun _ => β) (w := fun x => w x.val)
      (A := fun x => A x.val) (fun _ => hβ) (fun x => h.axis_field x.val)
      (fun x => h.axis_pin x.val) x y
  have hq : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
  have hm := row_le (u := tail (Λ := Λ)) (v := head) (J := fun _ => β) (f := weightAt r y.val)
    (w := fun x => w x.val) (A := fun x => A x.val) hae (fun _ => hβ) (fun x => h.axis_field x.val) (fun x j => h.pin_nonneg x.val j)
    (fun x => h.axis_pin x.val) hf y
  have h₁ := mass_sum_le (m := fun x : ↥Λ => w x.val e - 2 * A x.val e) hf hK
    (fun x => h.mass x.val)
  have h₂ := bond_sum_le hβ hq hf hK (weight_gap hr y.val)
  have h₃ : weightAt r y.val y = 1 := by rw [weightAt, sub_self, length_zero, mul_zero, Real.exp_zero]
  exact absorb hκ (Finset.sum_nonneg fun x _ => mul_nonneg (hf x) (hK x)) hs
    (h₁.trans (hm.trans (add_le_add h₃.le h₂)))

end Decay

theorem hasDecay {N : ℕ+} {β : ℝ} (hβ : 0 ≤ β) : HasDecay N β := by
  classical
  intro κ hκ
  let r := Real.log (1 + κ / (12 * (β + 1)))
  have hq : 0 < κ / (12 * (β + 1)) := by positivity
  have hr : 0 < r := Real.log_pos (by linarith)
  have he : Real.exp r = 1 + κ / (12 * (β + 1)) := Real.exp_log (by linarith)
  have hs : 12 * (β * (Real.exp r - 1)) ≤ κ := by
    rw [he, add_sub_cancel_left]
    have h₁ : 12 * (β * (κ / (12 * (β + 1)))) = κ * (β / (β + 1)) := by
      field_simp
    rw [h₁]
    exact mul_le_of_le_one_right hκ.le ((div_le_one (by linarith)).mpr (by linarith))
  refine ⟨r, 2 / κ, hr, by positivity, fun a e hae Λ w A h x y => ?_⟩
  rw [Decay.action_eq]
  have hK (z : ↥Λ) : 0 ≤ Decay.regionPair a β Λ w A z y :=
    Decay.pair_nonneg (u := Decay.tail (Λ := Λ)) (v := Decay.head) (J := fun _ => β)
      (w := fun x => w x.val) (A := fun x => A x.val) (fun _ => hβ) (fun x => h.axis_field x.val)
      (fun x => h.axis_pin x.val) z y
  refine ⟨hK x, ?_, fun j k hj hk => Decay.covariance_le_pair (u := Decay.tail (Λ := Λ))
    (v := Decay.head) (J := fun _ => β) (w := fun x => w x.val) (A := fun x => A x.val)
    (fun _ => hβ) (fun x => h.axis_field x.val) (fun x j => h.pin_nonneg x.val j)
    (fun x => h.axis_pin x.val) hj.symm hk.symm x y⟩
  have hsum := Decay.weighted_row_le (Λ := Λ) hβ hκ hae h hr.le hs y
  have h₁ := (Finset.single_le_sum (f := fun z : ↥Λ =>
    Decay.weightAt r y.val z * Decay.regionPair a β Λ w A z y)
    (fun z _ => mul_nonneg (Real.exp_pos _).le (hK z)) (Finset.mem_univ x)).trans hsum
  change Real.exp (r * length (x.val - y.val)) * Decay.regionPair a β Λ w A x y ≤ _ at h₁
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
