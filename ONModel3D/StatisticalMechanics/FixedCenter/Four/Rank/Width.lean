module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Regular

/-! Class widths double as the block radius is halved. The same
formula serves the upper diagonal estimate and the two-column estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

variable {T : Type} [Fintype T] [DecidableEq T] {K : Matrix T T ℝ}
  {p L Y M : ℝ} {n i j : ℕ} {B : ℕ → Matrix T T ℝ} {f : ℕ → ℝ}

def width (A : ℝ) (n j : ℕ) := A / radius (n-j)

theorem width_nonneg {A : ℝ} (ha : 0 ≤ A) (n j : ℕ) : 0 ≤ width A n j :=
  div_nonneg ha (radius_pos _).le

theorem width_mul (A : ℝ) (n j : ℕ) : width A n j * radius (n-j) = A :=
  div_mul_cancel₀ _ (radius_pos _).ne'

theorem width_succ (A : ℝ) (hj : j < n) : width A n (j+1) = 2 * width A n j := by
  rw [width, width, show n-j = (n-(j+1))+1 by omega, radius_succ]
  ring

theorem width_last (A : ℝ) (n : ℕ) : width A n n = A := by simp [width, radius]

theorem width_mono {A : ℝ} (ha : 0 ≤ A) (n : ℕ) (hij : i ≤ j) :
    width A n i ≤ width A n j :=
  div_le_div_of_nonneg_left ha (radius_pos _) (radius_mono (Nat.sub_le_sub_left hij n))

theorem absorb_sq {c : ℝ} (hL : 1024 ≤ L) (hc : c ≤ 1048576) (h : i + 2 ≤ j) :
    c * L^i ≤ L^j := by
  have h₁ : 1 ≤ L := by linarith only [hL]
  have h₂ : c ≤ L^2 := hc.trans (by
    rw [show (1048576:ℝ) = 1024^2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) hL 2)
  calc
    _ ≤ L^2 * L^i := mul_le_mul_of_nonneg_right h₂ (pow_nonneg (by linarith) _)
    _ = L^(i+2) := by rw [mul_comm, pow_add]
    _ ≤ _ := pow_le_pow_right₀ h₁ h

namespace Estimates

theorem width_initial (h : Estimates K p L Y n B f) :
    width L n 0 ≤ 2 * L * √p := by
  rw [width, Nat.sub_zero, div_le_iff₀ (radius_pos _)]
  have hp := h.pos
  have hh := (div_le_iff₀ (by positivity : 0 < √p)).mp h.large
  linarith only [mul_le_mul_of_nonneg_left hh h.positive.le]

theorem layer (h : Estimates K p L Y n B f) (hj : j < n) :
    16 * width L n (j+1) *
        (4 * lowTail K (B (n-j)) (width L n j) + 8 * f (n-j) +
          4 * price L (n-j) * (indices h.psd (4 * price L n)).card) ≤
      1280 * L^2 * p * Y := by
  have hl := h.positive
  have hp := h.pos
  have hy := h.nonneg
  have hr := radius_pos (n-j)
  have he : 4 * lowTail K (B (n-j)) (width L n j) + 8 * f (n-j) ≤
      8 * L * p * radius (n-j) * Y := by
    have hm := h.charge _ (Nat.sub_le n j)
    have hq := mul_le_mul_of_nonneg_right h.one
      (by positivity : 0 ≤ p * radius (n-j) * Y)
    rw [width]
    linarith only [hm, hq, lowTail_nonneg K (B (n-j)) (L / radius (n-j))]
  have hu : 4 * price L (n-j) * (indices h.psd (4 * price L n)).card ≤
      32 * L * p * radius (n-j) * Y := by
    refine (mul_le_mul_of_nonneg_left (h.rank (Nat.sub_le n j))
      (mul_nonneg (by norm_num) (price_pos hl _).le)).trans_eq ?_
    rw [price]
    field_simp
    ring
  rw [width_succ L hj]
  refine (mul_le_mul_of_nonneg_left (add_le_add he hu)
    (show 0 ≤ 16 * (2 * width L n j) by
      have := width_nonneg hl.le n j
      positivity)).trans_eq ?_
  rw [width]
  field_simp
  ring

end Estimates

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
