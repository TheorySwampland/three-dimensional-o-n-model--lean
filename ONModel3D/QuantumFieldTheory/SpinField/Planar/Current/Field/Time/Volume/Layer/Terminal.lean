module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Plain

/-! In the last layer, use the amplitude at the lattice unit to
pay for the single remaining axial factor. The record then supplies
the same number of amplitudes as in the displaced estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open NonGaussian
open Threshold (axial axial_pos axial_antitone free_at_chi)
open Qualification (amplitude amplitude_pos)
open Bridge.Chain.Adaptive (Record amplitude_width)

variable {A ρ C : ℝ} {k s : ℕ}

private theorem quarter (hρ : ρ ≤ 3) (hs : s+2 ≤ k) (hr : Record model ρ A k) :
    72 * amplitude model (2^(k-s)/4) ≤ 4608*A*((2:ℝ)^s)^3 * amplitude model (2^k) := by
  have hl : (2:ℕ)^(k-s)/4 = 2^(k-s-2) := by
    rw [show k-s = (k-s-2)+2 by omega,pow_add]
    simp
  have hb := (amplitude_width (ν := model) (ρ := ρ) (k-s-2)).trans
    (hr.width_cube free_at_chi hρ (t := s+2) (by omega))
  rw [hl]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 72)).trans_eq
    (by rw [pow_add]; ring)

private theorem axial_cost (hρ : ρ ≤ 3) (hr : Record model ρ A k) (s : ℕ) :
    axial model (2^(k-s)) ≤
      (axial model 1 / amplitude model 1 * A) * ((2:ℝ)^k)^24 * amplitude model (2^k) := by
  have hd := (amplitude_width (ν := model) (ρ := ρ) 0).trans
    (hr.width_cube free_at_chi hρ (t := k) (zero_add k))
  rw [pow_zero] at hd
  have hg := axial_pos free_at_chi 1
  have hb := amplitude_pos free_at_chi 1
  have hp := amplitude_pos free_at_chi (2^k)
  have hA := hr.one
  have h := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_pow₀ one_le_two : (1:ℝ) ≤ 2^k) (by decide : 3 ≤ 24))
    (zero_le_one.trans hA)) hp.le)
  refine (axial_antitone free_at_chi Nat.one_le_two_pow).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hb]
  exact (mul_le_mul_of_nonneg_left h hg.le).trans_eq (by ring)

theorem terminal_fee (hA : 1 ≤ A) (hρ : ρ ≤ 3) (m : ℕ) (hC : 0 < C) :
    ∃ J > (0:ℝ), ∀ k s : ℕ, s+2 ≤ k → Record model ρ A k →
      ∀ n : ℝ, 0 ≤ n → n ≤ cells k →
        terminalFee model m (2^(k-s)) C n ≤
          J * (((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^k)^24) *
            (amplitude model (2^k))^(m+2) * (n^m * cells k) := by
  let D := axial model 1 / amplitude model 1 * A
  have hA' := zero_lt_one.trans_le hA
  have hD : 0 < D := mul_pos (div_pos (axial_pos free_at_chi _) (amplitude_pos free_at_chi _)) hA'
  refine ⟨C * (4608*A)^(m+1) * D * ((m:ℝ)+2),by positivity,fun k s hs hr n hn hn' => ?_⟩
  have hb := amplitude_pos free_at_chi (2^k)
  have hl : 0 ≤ 72 * amplitude model (2^(k-s)/4) :=
    mul_nonneg (by norm_num) (amplitude_pos free_at_chi _).le
  have hpow : (72 * amplitude model (2^(k-s)/4))^(m+1) ≤
      (4608*A)^(m+1) * ((2:ℝ)^s)^(3*(m+2)) * amplitude model (2^k)^(m+1) := by
    refine (pow_le_pow_left₀ hl (quarter hρ hs hr) (m+1)).trans ?_
    rw [mul_pow,mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega)) (by positivity)) (by positivity)
  have hax : axial model (2^(k-s)) ≤ D * ((2:ℝ)^k)^24 * amplitude model (2^k) :=
    axial_cost hρ hr s
  have hy : n^(m+1) ≤ n^m * cells k := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hn' (pow_nonneg hn _)
  unfold terminalFee
  have ha := axial_pos free_at_chi (2^(k-s))
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hax ha.le (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
