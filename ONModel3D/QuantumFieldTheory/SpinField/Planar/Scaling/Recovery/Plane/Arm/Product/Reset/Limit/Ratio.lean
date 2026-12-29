module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The share of one amplitude in the sum of two amplitudes is computed
from approximate reciprocals of both. The error is linear in the errors of
the reciprocals and in the cutoff of a small denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Limit

open Collar (Rule)

/-- The share of the first argument after removing negative parts. -/
def share (A B η x y : ℝ) : ℝ := max 0 (A * x) / max (max 0 (A * x) + max 0 (B * y)) η

theorem share_mem {A B η : ℝ} (hη : 0 < η) (x y : ℝ) : 0 ≤ share A B η x y ∧ share A B η x y ≤ 1 := by
  have hx : 0 ≤ max 0 (A * x) := le_max_left _ _
  have hy : 0 ≤ max 0 (B * y) := le_max_left _ _
  have hd : 0 < max (max 0 (A * x) + max 0 (B * y)) η := hη.trans_le (le_max_right _ _)
  exact ⟨div_nonneg hx hd.le, (div_le_one hd).mpr ((le_add_of_nonneg_right hy).trans (le_max_left _ _))⟩

private theorem max_sub (x y c : ℝ) : |max x c - max y c| ≤ |x - y| := abs_max_sub_max_le_abs _ _ _

theorem rule_share {A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 < η) :
    Rule ((2 * A + B) / η) (share A B η) where
  nonneg := div_nonneg (by positivity) hη.le
  measurable := by unfold share; fun_prop
  le_one x y := by
    have h := share_mem (A := A) (B := B) hη x y
    exact (abs_of_nonneg h.1).trans_le h.2
  modulus x y x' y' := by
    let n := max 0 (A * x)
    let n' := max 0 (A * x')
    let d := max (n + max 0 (B * y)) η
    let d' := max (n' + max 0 (B * y')) η
    have hd : 0 < d := hη.trans_le (le_max_right _ _)
    have hd' : 0 < d' := hη.trans_le (le_max_right _ _)
    have hn' : 0 ≤ n' := le_max_left _ _
    have hnd : n' ≤ d' := (le_add_of_nonneg_right (le_max_left _ _)).trans (le_max_left _ _)
    have h₁ : |n - n'| ≤ A * |x - x'| := by
      have h := max_sub (A * x) (A * x') 0
      rw [max_comm (A * x), max_comm (A * x'), ← mul_sub, abs_mul, abs_of_nonneg hA] at h
      exact h
    have h₂ : |max 0 (B * y) - max 0 (B * y')| ≤ B * |y - y'| := by
      have h := max_sub (B * y) (B * y') 0
      rw [max_comm (B * y), max_comm (B * y'), ← mul_sub, abs_mul, abs_of_nonneg hB] at h
      exact h
    have h₃ : |d - d'| ≤ A * |x - x'| + B * |y - y'| := by
      refine (max_sub _ _ η).trans ?_
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    have hs : |share A B η x y - share A B η x' y'| ≤ (2 * A + B) / η * (|x - x'| + |y - y'|) := by
      have he : share A B η x y - share A B η x' y' = (n - n') / d + n' / d' * ((d' - d) / d) := by
        change n / d - n' / d' = _
        field_simp
        ring
      have hq : n' / d' ≤ 1 := (div_le_one hd').mpr hnd
      have hη' (q : ℝ) (hq : 0 ≤ q) : q / d ≤ q / η := div_le_div_of_nonneg_left hq hη (le_max_right _ _)
      calc
        _ ≤ |n - n'| / d + |d' - d| / d := by
          rw [he]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_of_pos hd]
          · rw [abs_mul, abs_div (d' - d), abs_of_pos hd, abs_of_nonneg (div_nonneg hn' hd'.le)]
            exact mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hd.le) hq
        _ ≤ (A * |x - x'|) / η + (A * |x - x'| + B * |y - y'|) / η := by
          refine add_le_add ((hη' _ (abs_nonneg _)).trans (div_le_div_of_nonneg_right h₁ hη.le))
            ((hη' _ (abs_nonneg _)).trans (div_le_div_of_nonneg_right ?_ hη.le))
          rwa [abs_sub_comm]
        _ ≤ _ := by
          rw [← add_div, div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hη.le
          nlinarith only [mul_nonneg hA (abs_nonneg (y - y')), mul_nonneg hB (abs_nonneg (x - x')),
            mul_nonneg hA (abs_nonneg (y - y'))]
    have h₀ := share_mem (A := A) (B := B) hη x y
    have h₀' := share_mem (A := A) (B := B) hη x' y'
    have h₁' : |share A B η x y - share A B η x' y'| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [h₀, h₀'], by linarith only [h₀, h₀']⟩
    rw [← sq_abs]
    nlinarith only [hs, h₁', abs_nonneg (share A B η x y - share A B η x' y')]

private theorem positive_part {α q s : ℝ} (hα : 0 ≤ α) (hq : 0 ≤ q) :
    |max 0 s * q - α| ≤ |s * q - α| := by
  rcases le_total 0 s with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, zero_mul, zero_sub, abs_neg, abs_of_nonneg hα]
    refine le_trans ?_ (neg_le_abs _)
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hq]

/-- Here u and v are the two amplitudes on a row of mass square root m,
and α is the amplitude of the true law. -/
theorem share_error {A B η x y u v m α : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hα : 0 ≤ α) (h₀ : m = 0 → α = 0) :
    |v / (u + v) - share A B η x y| * α ≤
      |A * x * (m * u) - α| + |B * y * (m * v) - α| + η * (m * u + m * v) := by
  let s := max 0 (A * x)
  let q := max 0 (B * y)
  let e := |A * x * (m * u) - α| + |B * y * (m * v) - α|
  have hs : 0 ≤ s := le_max_left _ _
  have hq : 0 ≤ q := le_max_left _ _
  have hmu := mul_nonneg hm hu
  have hmv := mul_nonneg hm hv
  have h₁ : |s * (m * u) - α| ≤ |A * x * (m * u) - α| := positive_part hα hmu
  have h₂ : |q * (m * v) - α| ≤ |B * y * (m * v) - α| := positive_part hα hmv
  have hshare := share_mem (A := A) (B := B) hη x y
  have hc : 0 ≤ v / (u + v) ∧ v / (u + v) ≤ 1 :=
    ⟨div_nonneg hv (add_nonneg hu hv), div_le_one_of_le₀ (le_add_of_nonneg_left hu) (add_nonneg hu hv)⟩
  have hdiff : |v / (u + v) - share A B η x y| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hc, hshare], by linarith only [hc, hshare]⟩
  have hηm : 0 ≤ η * (m * u + m * v) := mul_nonneg hη.le (add_nonneg hmu hmv)
  change _ ≤ e + _
  by_cases hsmall : α ≤ e
  · exact (mul_le_of_le_one_left hα hdiff).trans (hsmall.trans (le_add_of_nonneg_right hηm))
  have hsmall' : e < α := not_le.mp hsmall
  have he₀ : 0 ≤ e := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hαp : 0 < α := he₀.trans_lt hsmall'
  have hmp : 0 < m := hm.lt_of_ne fun h => hαp.ne' (h₀ h.symm)
  have hsum : α ≤ s * (m * u) + q * (m * v) := by
    linarith only [abs_le.mp h₁, abs_le.mp h₂, hsmall', show e = |A * x * (m * u) - α| + |B * y * (m * v) - α| from rfl]
  rcases le_total (s + q) η with hle | hle
  · refine (mul_le_of_le_one_left hα hdiff).trans ((hsum.trans ?_).trans (le_add_of_nonneg_left he₀))
    nlinarith only [mul_nonneg hq hmu, mul_nonneg hs hmv, mul_le_mul_of_nonneg_right hle (add_nonneg hmu hmv)]
  · have hsq : 0 < s + q := hη.trans_le hle
    have huv : 0 < u + v := by
      by_contra h
      have hu₀ : u = 0 := le_antisymm (by linarith only [h, hv]) hu
      have hv₀ : v = 0 := le_antisymm (by linarith only [h, hu]) hv
      rw [hu₀, hv₀, mul_zero, mul_zero, mul_zero, add_zero] at hsum
      exact hαp.not_ge hsum
    have hval : share A B η x y = s / (s + q) := by
      change s / max (s + q) η = _
      rw [max_eq_left hle]
    have hden : 0 < m * (u + v) * (s + q) := by positivity
    have hd : α ≤ m * (u + v) * (s + q) := hsum.trans (by
      nlinarith only [mul_nonneg hq hmu, mul_nonneg hs hmv])
    have hid : v / (u + v) - s / (s + q) =
        ((q * (m * v) - α) - (s * (m * u) - α)) / (m * (u + v) * (s + q)) := by
      field_simp
      ring
    rw [hval, hid, abs_div, abs_of_pos hden, div_mul_eq_mul_div]
    refine ((div_le_iff₀ hden).mpr ?_).trans (le_add_of_nonneg_right hηm)
    have habs : |(q * (m * v) - α) - (s * (m * u) - α)| ≤ e :=
      (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (add_comm _ _))
    exact mul_le_mul habs hd hα he₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Limit
end
