module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Pointwise

/-! A deterministic collection of block estimates. The common
majorant Y absorbs both the volume and the normalized errors at all levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

variable {T : Type} [Fintype T] [DecidableEq T] {K : Matrix T T ℝ}
  {p L Y M : ℝ} {n i j : ℕ} {B : ℕ → Matrix T T ℝ} {f : ℕ → ℝ}

def radius (j : ℕ) : ℝ := 2 ^ j

def price (L : ℝ) (j : ℕ) : ℝ := L * radius j ^ 2

theorem radius_one (j : ℕ) : 1 ≤ radius j := one_le_pow₀ one_le_two

theorem radius_pos (j : ℕ) : 0 < radius j := zero_lt_one.trans_le (radius_one j)

theorem radius_succ (j : ℕ) : radius (j+1) = radius j * 2 := pow_succ _ _

theorem radius_add (i j : ℕ) : radius (i + j) = radius i * radius j := pow_add _ _ _

theorem radius_mono {i j : ℕ} (h : i ≤ j) : radius i ≤ radius j := pow_le_pow_right₀ one_le_two h

theorem radius_le_iff {i j : ℕ} : radius i ≤ radius j ↔ i ≤ j :=
  pow_le_pow_iff_right₀ one_lt_two

theorem price_pos (hL : 0 < L) (i : ℕ) : 0 < price L i :=
  mul_pos hL (sq_pos_of_pos (radius_pos i))

theorem absorb {c : ℝ} (hL : 1024 ≤ L) (hc : c ≤ 1024) (h : i < j) :
    c * L^i ≤ L^j := by
  have h₁ : 1 ≤ L := by linarith only [hL]
  calc
    _ ≤ L * L^i := mul_le_mul_of_nonneg_right (hc.trans hL) (pow_nonneg (by linarith) _)
    _ = L^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ h

theorem admissible {p R : ℝ} (hp : 0 < p) (hr : 0 ≤ R) (hR : R ≤ 1 / √p) :
    p * R ^ 2 ≤ 1 := by
  have h := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp hR
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow, Real.sq_sqrt hp.le, one_pow, mul_comm] at h'

structure Estimates (K : Matrix T T ℝ) (p L Y : ℝ) (n : ℕ)
    (B : ℕ → Matrix T T ℝ) (f : ℕ → ℝ) : Prop where
  psd : K.PosSemidef
  diag : ∀ i, K i i ≤ 1
  slack : 1024 ≤ L
  pos : 0 < p
  card : (Fintype.card T : ℝ) ≤ Y
  levels : (n : ℝ) + 1 ≤ L
  small : radius n ≤ 1 / √p
  large : 1 / √p ≤ radius n * 2
  scale : ∀ j ≤ n, Scale K (B j) (price L j) (f j)
  charge : ∀ j ≤ n, lowTail K (B j) (L / radius j) + f j ≤ p * radius j * Y

namespace Estimates

variable (h : Estimates K p L Y n B f)

theorem one (h : Estimates K p L Y n B f) : 1 ≤ L := by linarith only [h.slack]

theorem positive (h : Estimates K p L Y n B f) : 0 < L := zero_lt_one.trans_le h.one

theorem nonneg (h : Estimates K p L Y n B f) : 0 ≤ Y := (Nat.cast_nonneg _).trans h.card

theorem high (h : Estimates K p L Y n B f) (hj : j ≤ n) : p * radius j^2 ≤ 1 :=
  admissible h.pos (radius_pos j).le ((radius_mono hj).trans h.small)

theorem length (h : Estimates K p L Y n B f) (hj : j ≤ n) : (j : ℝ) ≤ L := by
  have ht : (j : ℝ) ≤ n := by exact_mod_cast hj
  linarith only [ht, h.levels]

theorem size_le (h : Estimates K p L Y n B f) (hj : j ≤ n) :
    size K (B j) (f j) ≤ 2 * L / radius j * Y := by
  have hR := radius_pos j
  have ha : ∑ i, low K (B j) i ≤ lowTail K (B j) (L / radius j) +
      (Fintype.card T : ℝ) * (L / radius j) := by
    rw [lowTail, ← card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact (sub_le_iff_le_add.mp (le_max_left _ _))
  have hb : p * radius j ≤ L / radius j := by
    rw [le_div_iff₀ hR, mul_assoc, ← sq]
    exact (h.high hj).trans h.one
  have hc := mul_le_mul_of_nonneg_right h.card (div_nonneg h.positive.le hR.le)
  have hd := mul_le_mul_of_nonneg_right hb h.nonneg
  rw [size, mul_div_assoc]
  linarith only [ha, h.charge _ hj, hc, hd]

theorem trace_le (h : Estimates K p L Y n B f) (hj : j ≤ n) :
    (upper h.psd (4 * price L j)).trace ≤ 8 * L / radius j * Y := by
  refine ((h.scale j hj).trace_le h.psd).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.size_le hj) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Estimates

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
