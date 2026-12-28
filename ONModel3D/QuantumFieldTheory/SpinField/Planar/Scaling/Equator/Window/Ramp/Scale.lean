module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A dyadic length is chosen from the actual outer radius at
every stage. The new ratio lies between the square and twice the square
of the old ratio. Recursion will be on the dyadic exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open Filter

/-- p is a common upper bound for the precision exponent, the
reciprocal width exponent and the lower length requirement. -/
structure Rate where
  p : ℕ
  α : ℝ
  C : ℝ
  H : ℝ
  degree : 2 ≤ p
  pos : 0 < α
  small : α ≤ 1
  constant : 1 ≤ C
  large : 8 ^ p ≤ H
  decay : 4 ≤ H ^ α

/-- Ratio of the outer radius to a dyadic length. -/
def ratio (r n : ℕ) : ℝ := r / (2 : ℝ) ^ n

theorem choose_ratio {r : ℕ} {x : ℝ} (hx : 0 < x) (hr : x ≤ r) :
    ∃ n, x ≤ ratio r n ∧ ratio r n < 2 * x := by
  obtain ⟨n, h, k⟩ := exists_nat_pow_near ((one_le_div hx).mpr hr) (show 1 < (2:ℝ) by norm_num)
  rw [pow_succ] at k
  refine ⟨n, (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr ?_,
    (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hx).mp h
  · exact ((div_lt_iff₀ hx).mp k).trans_eq (by ring)

theorem ratio_order {r m n : ℕ} (h : ratio r n < ratio r m) : m < n := by
  by_contra! h'
  exact h.not_ge (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) h'))

structure Ready (d : Rate) (r : ℕ) (w N : ℝ) : Prop where
  large : d.H ≤ N
  radius : N ^ d.p ≤ r
  width : (1 / w) ^ d.p ≤ N

variable {d : Rate} {r n : ℕ} {w N Z : ℝ}

theorem Rate.two (d : Rate) : 2 ≤ d.H := by
  have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (8:ℝ)) d.degree
  exact (by norm_num : 2 ≤ (8:ℝ)^2).trans (h.trans d.large)

theorem Ready.two (h : Ready d r w N) : 2 ≤ N := d.two.trans h.large

theorem Ready.power (h : Ready d r w N) : 4 ≤ N ^ d.α :=
  d.decay.trans (Real.rpow_le_rpow (by linarith [d.two]) h.large d.pos.le)

theorem Ready.next (h : Ready d r w N) (hw : 0 < w)
    (hl : N ^ 2 ≤ Z) (hu : Z ≤ N ^ 3) (hr : N ^ (4 * d.p) ≤ r) :
    Ready d r (w / 8) Z := by
  have h1 : 1 ≤ N := by linarith [h.two]
  have hn : 0 ≤ N := by linarith
  have hz : 0 ≤ Z := (sq_nonneg N).trans hl
  refine ⟨h.large.trans ((le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)).trans hl), ?_, ?_⟩
  · calc
      Z ^ d.p ≤ (N ^ 3) ^ d.p := pow_le_pow_left₀ hz hu _
      _ = N ^ (3 * d.p) := (pow_mul N 3 d.p).symm
      _ ≤ N ^ (4 * d.p) := pow_le_pow_right₀ h1 (Nat.mul_le_mul_right _ (by decide))
      _ ≤ r := hr
  · rw [show (1:ℝ) / (w / 8) = 8 * (1 / w) by rw [one_div, inv_div]; ring, mul_pow]
    exact (mul_le_mul (d.large.trans h.large) h.width (by positivity) hn).trans
      (by simpa only [sq] using hl)

theorem Ready.child (h : Ready d r w (ratio r n))
    (hr : ratio r n ^ (4 * d.p) ≤ r) :
    ∃ m < n, ratio r n ^ 2 ≤ ratio r m ∧ ratio r m ≤ ratio r n ^ 3 := by
  have hs := h.two
  have h1 : 1 ≤ ratio r n := by linarith
  have h2 : 2 ≤ 4 * d.p := by have := d.degree; omega
  obtain ⟨m, hl, hu⟩ := choose_ratio (x := ratio r n ^ 2)
    (by have : 0 < ratio r n := by linarith
        positivity) ((pow_le_pow_right₀ h1 h2).trans hr)
  refine ⟨m, ratio_order (lt_of_lt_of_le ?_ hl), hl, hu.le.trans ?_⟩
  · nlinarith
  · rw [pow_succ (ratio r n) 2, mul_comm]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem Ready.cap (h : Ready d r w N) (hl : N ^ 2 ≤ Z) (hu : Z ≤ N ^ 3) :
    Z ^ (32 * d.p) ≤ N ^ (96 * d.p) := by
  have hz := (sq_nonneg N).trans hl
  apply (pow_le_pow_left₀ hz hu (32 * d.p)).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith [h.two]) (by omega)

theorem Ready.growth (h : Ready d r w N) (hl : N ^ 2 ≤ Z) :
    4 * N ^ d.α ≤ Z ^ d.α := by
  have hn : 0 ≤ N := by linarith [h.two]
  calc
    _ ≤ (N ^ d.α) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right h.power (Real.rpow_nonneg hn _)
    _ = (N ^ 2) ^ d.α := by
      rw [← Real.rpow_mul_natCast hn, mul_comm d.α, Real.rpow_natCast_mul hn]
    _ ≤ Z ^ d.α := Real.rpow_le_rpow (sq_nonneg _) hl d.pos.le

theorem Rate.start (d : Rate) {r : ℕ} (hr : (2 * d.H) ^ (4 * d.p) ≤ r) :
    ∃ n, Ready d r 1 (ratio r n) ∧ ratio r n < 2 * d.H ∧ ratio r n ^ (4 * d.p) ≤ r := by
  have h1 : 1 ≤ 2 * d.H := by linarith [d.two]
  have hh : d.H ≤ r := (show d.H ≤ 2 * d.H by linarith [d.two]).trans
    ((le_self_pow₀ h1 (by have := d.degree; omega)).trans hr)
  obtain ⟨n, hl, hu⟩ := choose_ratio (by linarith [d.two] : 0 < d.H) hh
  have ha : 1 ≤ ratio r n := by linarith [d.two]
  have eh := (pow_le_pow_left₀ (by linarith : 0 ≤ ratio r n) hu.le (4 * d.p)).trans hr
  exact ⟨n, ⟨hl, (pow_le_pow_right₀ ha (by omega : d.p ≤ 4 * d.p)).trans eh,
    by simpa using ha⟩, hu, eh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
