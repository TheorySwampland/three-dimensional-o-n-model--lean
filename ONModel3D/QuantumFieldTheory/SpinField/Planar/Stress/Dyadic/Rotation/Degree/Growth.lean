module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Flat
import Mathlib.Tactic.ByContra

/-! # Growth under simultaneous doubling -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

/-- The normalized envelope in the positive quadrant. -/
def ratio (g : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) := g k t / ((k:ℝ) * t)

namespace Prepared

variable {g : ℕ → ℝ → ℝ} {N : ℝ} (h : Prepared g N)
include h

private theorem next_order (k : ℕ) (hk : (k:ℝ)+1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (N^16)) :
    ((k:ℝ)+1) * g k t ≤ k * g (k+1) t := by
  induction k with
  | zero => simpa using h.first t ht
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have h₁ := ih (by linarith)
    have h₂ := h.order k (by linarith) t ht
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (k:ℝ)+1)]

theorem order_mono {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : (k:ℝ) ≤ N)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ N^16) : ratio g j t ≤ ratio g k t := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    rw [Nat.cast_succ] at hk
    refine (ih (by linarith)).trans ?_
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hq := h.next_order k hk ⟨ht.le,ht'⟩
    rw [ratio, ratio, Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hq ht.le]

theorem height_mono {j : ℕ} (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ N)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ N^16) :
    ratio g j t ≤ ratio g j u := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hpu := ht.trans_le htu
  obtain ⟨m,hm⟩ := h.slope j hj' t ⟨ht.le,htu.trans hu⟩
  have h₁ := (hm 0 ⟨le_rfl, by positivity⟩).trans (h.axis j hj')
  have h₂ := hm u ⟨hpu.le,hu⟩
  have hq : g j t * u ≤ g j u * t := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr htu),
      mul_le_mul_of_nonneg_right h₂ ht.le]
  rw [ratio, ratio, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hq hp.le]

theorem mono {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : (k:ℝ) ≤ N)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ N^16) :
    ratio g j t ≤ ratio g k u :=
  (h.order_mono hj hjk hk ht (htu.trans hu)).trans
    (h.height_mono (hj.trans hjk) hk ht htu hu)

theorem bounded {j : ℕ} (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ N)
    {t : ℝ} (ht : 0 < t) (hl : N^8 ≤ t) (hu : t ≤ N^16) :
    ratio g j t ≤ 7/2 := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  rw [ratio, div_le_iff₀ (by positivity)]
  linarith only [h.top j hj' t ⟨hl,hu⟩]


theorem double {j : ℕ} {b : ℝ} (hj : 1 ≤ j) (hj' : 2*(j:ℝ) ≤ N)
    (hb : 0 < b) (hl : N^8 ≤ b) (hu : 2*b ≤ N^16) :
    (1+rise) * ratio g j b ≤ ratio g (2*j) (2*b) := by
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h₂ : (↑(2*j):ℝ) ≤ N := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hj'
  by_cases hp : 0 < ratio g j b
  · by_contra! hneg
    apply no_flat h.slope h.order hj hj' hb hu hp (h.bounded hj (by linarith) hb hl (by linarith))
    intro k hjk hk t ht
    have hk' := le_trans (Nat.cast_le.mpr hk) h₂
    have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have htp := hb.trans_le ht.1
    have h₁ := h.mono hj hjk hk' hb ht.1 (ht.2.trans hu)
    have h₃ := (h.mono (hj.trans hjk) hk h₂ htp ht.2 hu).trans hneg.le
    change ratio g j b ≤ g k t / ((k:ℝ)*t) at h₁
    change g k t / ((k:ℝ)*t) ≤ (1+rise) * ratio g j b at h₃
    rw [le_div_iff₀ (by positivity)] at h₁
    rw [div_le_iff₀ (by positivity)] at h₃
    exact ⟨by linarith only [h₁], by linarith only [h₃]⟩
  refine le_trans ?_ (h.mono hj (by omega) h₂ hb (by linarith) hu)
  linarith only [mul_nonpos_of_nonneg_of_nonpos rise_pos.le (not_lt.mp hp)]

theorem iterate (n : ℕ) {j : ℕ} {b : ℝ} (hj : 1 ≤ j) (hb : 0 < b) (hl : N^8 ≤ b)
    (hj' : (2:ℝ)^n * j ≤ N) (hu : (2:ℝ)^n * b ≤ N^16) :
    (1+rise)^n * ratio g j b ≤ 7/2 := by
  induction n generalizing j b with
  | zero =>
    rw [pow_zero, one_mul] at hj' hu ⊢
    exact h.bounded hj hj' hb hl hu
  | succ n ih =>
    have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have h₂ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [pow_succ, mul_assoc] at hj' hu
    have he := h.double hj (le_trans (le_mul_of_one_le_left (by positivity) h₂) hj') hb hl
      (le_trans (le_mul_of_one_le_left (by positivity) h₂) hu)
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left he (pow_nonneg (by linarith [rise_pos] : 0 ≤ 1+rise) n)).trans ?_
    exact ih (by omega) (by positivity) (by linarith) (by push_cast; exact hj') hu

end Prepared

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
