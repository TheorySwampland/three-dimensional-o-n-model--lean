module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the half-disk estimate at arbitrary real radii from
increments of the angular moment on the integer dyadic grid. The
local bound also applies before the increments are known to be
uniformly bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M A B K R : ℝ}

theorem real_band (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : ∀ n : ℕ, moment S (2^(n+1)) - moment S (2^n) ≤ A)
    {r : ℝ} (hr : 0 < r) :
    moment S (2*r) - moment S r ≤ max |moment S 2| (2*A) := by
  rcases le_total r 1 with h | h
  · have hm := moment_mono hs he (mul_pos two_pos hr).le
      (mul_le_of_le_one_right zero_le_two h)
    have hz : 0 ≤ moment S r := intervalIntegral.integral_nonneg_of_forall pi_div_two_pos.le
      (radial_nonneg hs he le_rfl hr.le)
    exact le_max_of_le_left ((sub_le_self _ hz).trans (hm.trans (le_abs_self _)))
  obtain ⟨n, hn, hu⟩ := exists_nat_pow_near h one_lt_two
  have hl := moment_mono hs he (by positivity) hn
  have hd : 2*r ≤ 2^(n+1+1) := by
    rw [pow_succ _ (n+1), mul_comm]
    exact mul_le_mul_of_nonneg_right hu.le zero_le_two
  have hv := moment_mono hs he (by positivity) hd
  exact le_max_of_le_right (by linarith only [hb n, hb (n+1), hl, hv])

theorem annular_gap (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 1 ≤ R) (ha : Annular S (R/3) A) :
    2/3 * R^2 * TwoSided.pressure S (Step.halfDisk (10*R)) 0 ≤
      excess S R (8*R) + 4 * projection * (72 * A / π) := by
  have ht := ha.tail hs he hk hh (by linarith only [hr])
  rw [div_eq_mul_inv (24*A) π] at ht
  rw [div_eq_mul_inv (72*A) π]
  exact (gap hs hf he hk hh hr).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith only [ht]) (mul_pos (by norm_num) projection_pos).le))

theorem uniform (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K)
    (hx : ∀ R ≥ (1:ℝ), excess S R (8*R) ≤ B)
    (hb : ∀ n : ℕ, moment S (2^(n+1)) - moment S (2^n) ≤ A) :
    ∃ D, 0 ≤ D ∧ ∀ q > 0, q^2 * TwoSided.pressure S (Step.halfDisk q) 0 ≤ D := by
  let C := max |moment S 2| (2*A)
  have hc : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
  refine half_bound hs hf he hk hh hx (A := 72 * C / π) ?_
  intro R hr
  have hR : 0 < R/3 := by linarith
  have ha := annular_of_uniform hc (fun _ => real_band hs he hb) hR
  have ht := ha.tail hs he hk hh hR
  change R * (∫ x in Ioi (R/3), Shoulder.Corner.Lo S angle x) ≤ 72 * C / π
  rw [div_eq_mul_inv (24*C) π] at ht
  rw [div_eq_mul_inv (72*C) π]
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
