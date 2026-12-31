module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Kernel
import Mathlib.Tactic

/-! The real cosine and sine coefficients of the two layers may be
tested simultaneously. Opposite time frequencies cancel their skew
cross term in the limiting sum. No finite cut is assumed symmetric. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum

open Shape (wave omega)
open Mehler (half)
open scoped ComplexConjugate

variable {r R M : ℕ}

theorem pair_weight (r M : ℕ) (z w : ℂ) (j : ℤ) :
    |‖z + phase r M j * w‖^2| ≤ (‖z‖ + ‖w‖)^2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq ?_) _
  rw [norm_mul,phase_norm,one_mul]

private theorem amplitude_sq (r M : ℕ) (z w : ℂ) (j : ℤ) :
    ‖z + phase r M j * w‖^2 =
      ‖z‖^2 + ‖w‖^2 + 2 * ((z * star w) * conj (phase r M j)).re := by
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    norm_mul,phase_norm,one_mul,map_mul,Complex.star_def,← mul_assoc,
    mul_right_comm z]

private theorem even_pair (r M : ℕ) (k : Mode) (z w : ℂ) (j : ℤ) :
    (‖z + phase r M j * w‖ ^ 2 / wave M (j,k.val) +
      ‖z + phase r M (-j) * w‖ ^ 2 / wave M (-j,k.val)) / 2 =
      (‖z‖^2 + ‖w‖^2) * (1 / wave M (j,k.val)) +
      (2 * (z * star w).re) * ((phase r M j).re / wave M (j,k.val)) := by
  simp only [amplitude_sq,Complex.mul_re,Complex.conj_re,Complex.conj_im,phase_re,phase_im,
    wave_mode,Int.cast_neg,mul_neg,neg_mul,neg_div,neg_sq,Real.sin_neg,Real.cos_neg]
  ring

private theorem sums (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (k : Mode) :
    Summable (fun j : ℤ => 1 / wave M (j,k.val)) ∧
    Summable (fun j : ℤ => (phase r M j).re / wave M (j,k.val)) := by
  have hm := (Green.period_pos hr hM).ne'
  have hk := Mehler.omega_pos k
  constructor
  · simpa only [wave_mode,div_mul_cancel₀ _ hm] using
      (Green.variance hr hR hM hk).summable.mul_right (M:ℝ)
  simpa only [wave_mode,phase_re,div_mul_cancel₀ _ hm] using
    (Green.cross hr hR hM hk).summable.mul_right (M:ℝ)

theorem pair_sum (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (k : Mode) (z w : ℂ) :
    2 * omega k * ((∑' j : ℤ, ‖z + phase r M j * w‖ ^ 2 / wave M (j,k.val)) / M) =
      Mehler.variance (half r k) (half R k) * (‖z‖^2 + ‖w‖^2) +
        2 * Mehler.cross (half r k) (half R k) * (z * star w).re := by
  obtain ⟨hv,hc⟩ := sums hr hR hM k
  let q (j : ℤ) := ‖z + phase r M j * w‖^2 / wave M (j,k.val)
  have hw (j : ℤ) : 0 ≤ wave M (j,k.val) := Shape.wave_nonneg ..
  have hq : Summable q := by
    refine (hv.mul_left ((‖z‖+‖w‖)^2)).of_nonneg_of_le
      (fun j => div_nonneg (sq_nonneg _) (hw j)) (fun j => ?_)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (pair_weight r M z w j)) (hw j)
  have hq' : Summable (fun j => q (-j)) := (Equiv.neg ℤ).summable_iff.mpr hq
  have he : (∑' j, q j) = (‖z‖^2 + ‖w‖^2) * (∑' j : ℤ, 1 / wave M (j,k.val)) +
      (2 * (z * star w).re) * (∑' j : ℤ, (phase r M j).re / wave M (j,k.val)) := by
    calc
      _ = ∑' j, (q j + q (-j)) / 2 := by
        have heq : (∑' j, q (-j)) = ∑' j, q j := (Equiv.neg ℤ).tsum_eq q
        rw [tsum_div_const,hq.tsum_add hq',heq]
        ring
      _ = _ := by
        rw [← tsum_mul_left,← tsum_mul_left,← (hv.mul_left _).tsum_add (hc.mul_left _)]
        exact tsum_congr (even_pair r M k z w)
  rw [← variance_sum hr hR hM,← cross_sum hr hR hM]
  change 2 * omega k * ((∑' j, q j) / M) = _
  rw [he]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum
