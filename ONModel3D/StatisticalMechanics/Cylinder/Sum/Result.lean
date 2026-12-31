module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Limit
public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Pair
import Mathlib.Tactic

/-! Time-frequency summation for the joint reading of two spin layers.
The nonzero spatial coefficients use the stationary variance unit.
The zero spatial coefficient is tested only through the layer difference. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum

open Filter
open Shape (Power widths omega wave)
open Mehler (Label half)
open scoped Topology

variable {N : ℕ+} {β ρ m δ a : ℝ} {r R M : ℕ} [NeZero M]

private theorem normalize (hp : Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16)
    (i : Fin N) (k : Momentum) (A : ℤ → ℝ) {C D v : ℝ} (hA : ∀ j, |A j| ≤ C)
    (he : D * ((∑' j, A j / wave M (j,k)) / M) = v) :
    Tendsto (fun L => D * ((∑' j, A j * spectral N L β ρ m M δ i k j) / M)) widths
      (𝓝 (if i = 0 then 0 else v)) := by
  have ht := ((weighted_power hp hd hu i k A hA).div_const (M:ℝ)).const_mul D
  by_cases hi : i = 0
  · simpa only [ite_eq_left hi,zero_div,mul_zero] using ht
  simpa only [ite_eq_right hi,he] using ht

theorem variance (hp : Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (i : Fin N) (k : Label) :
    Tendsto (fun L => 2 * omega k.val * ((∑' j : ℤ, spectral N L β ρ m M δ i k.val.val j) / M))
      widths (𝓝 (if i = 0 then 0 else Mehler.variance (half r k.val) (half R k.val))) := by
  simpa only [one_mul] using normalize hp hd hu i k.val.val (fun _ => 1)
    (fun _ => abs_one.le) (variance_sum hr hR hM k.val)

theorem cross (hp : Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (i : Fin N) (k : Label) :
    Tendsto (fun L => 2 * omega k.val * ((∑' j : ℤ,
      (phase r M j).re * spectral N L β ρ m M δ i k.val.val j) / M))
      widths (𝓝 (if i = 0 then 0 else Mehler.cross (half r k.val) (half R k.val))) :=
  normalize hp hd hu i k.val.val (fun j => (phase r M j).re)
    (fun j => (Complex.abs_re_le_norm _).trans_eq (phase_norm r M j)) (cross_sum hr hR hM k.val)

theorem pair (hp : Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (i : Fin N) (k : Label) (z w : ℂ) :
    Tendsto (fun L => 2 * omega k.val * ((∑' j : ℤ,
      ‖z + phase r M j * w‖^2 * spectral N L β ρ m M δ i k.val.val j) / M)) widths
      (𝓝 (if i = 0 then 0 else
        Mehler.variance (half r k.val) (half R k.val) * (‖z‖^2 + ‖w‖^2) +
          2 * Mehler.cross (half r k.val) (half R k.val) * (z * star w).re)) :=
  normalize hp hd hu i k.val.val _ (pair_weight r M z w) (pair_sum hr hR hM k.val z w)

theorem difference_weight (r M : ℕ) (j : ℤ) : |‖phase r M j - 1‖^2| ≤ 4 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans_eq ?_
  rw [phase_norm,norm_one]
  norm_num

theorem difference (hp : Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (hρ : 0 < ρ) (i : Fin N) :
    Tendsto (fun L => (∑' j : ℤ, ‖phase r M j - 1‖^2 * spectral N L β ρ m M δ i 0 j) / M)
      widths (𝓝 (if i = 0 then 0 else ρ * ZeroMode.joint ρ r R)) := by
  simpa only [one_mul] using normalize hp hd hu i 0 _ (difference_weight r M)
    ((one_mul _).trans (difference_sum hr hR hM hρ))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum
