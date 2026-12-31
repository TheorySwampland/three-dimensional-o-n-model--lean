module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Jump
import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Moment
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Wave
import Mathlib.Tactic

/-! At the upper endpoint the zero mode is fixed by the magnetization.
The expansion and the rate for the bulk coefficient then control the
remaining transverse modes with a polynomial loss in their height. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (upper upper_pos upper_far)

variable {N : ℕ+} {M : ℕ} [NeZero M] {β ρ m d : ℝ}

private theorem at_upper {T u x y w b A C P K H r : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hw : 0 ≤ w) (hH : 1 ≤ H) (hp : w ≤ P * H^2)
    (hx : x = u / T) (hu : T * |u-1| ≤ A * r)
    (he : |T^2*(x-y) - w/ρ*b| ≤ C * H^4 * r)
    (hb : |b-ρ| ≤ K * r) (hr : 1/T ≤ r) :
    |T^2 * (y - 1/(w+T))| ≤ (A+C+P/ρ*K+P^2)*H^4*r := by
  have hh := one_le_pow₀ (n := 4) hH
  have hp' : w ≤ P * H^4 := by
    have hh' : 1 ≤ H^2 := one_le_pow₀ hH
    calc
      w ≤ w * H^2 := le_mul_of_one_le_right hw hh'
      _ ≤ P * H^2 * H^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = _ := by ring
  have h₁ : |T*(u-1)| ≤ A*H^4*r := by
    rw [abs_mul,abs_of_pos hT,mul_right_comm A]
    exact hu.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ T * |u-1|).trans hu) hh)
  have h₂ : |w/ρ*(b-ρ)| ≤ P/ρ*K*H^4*r := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hw hρ.le)]
    refine (mul_le_mul (div_le_div_of_nonneg_right hp' hρ.le) hb (abs_nonneg _)
      (div_nonneg (hw.trans hp') hρ.le)).trans_eq ?_
    ring
  have h₃ : |w^2/(w+T)| ≤ P^2*H^4*r := by
    rw [abs_of_nonneg (by positivity : 0 ≤ w^2/(w+T)), ← mul_one (w^2), mul_div_assoc]
    refine (mul_le_mul (pow_le_pow_left₀ hw hp 2)
      ((one_div_le_one_div_of_le hT (le_add_of_nonneg_left hw)).trans hr)
      (by positivity) (sq_nonneg _)).trans_eq ?_
    ring
  have hi : T^2 * (y - 1/(w+T)) =
      T*(u-1) - (T^2*(x-y)-w/ρ*b) - w/ρ*(b-ρ) - w^2/(w+T) := by
    rw [hx]
    field_simp
    ring
  rw [hi]
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add h₁ he)) h₂)) h₃).trans_eq ?_)
  ring

theorem endpoint (hρ : 0 < ρ) (hm : 0 < m) (hd : 0 < d) (hd' : d < 1/1000)
    (he : Expansion N β ρ m M d) (hn : Normalized N β ρ m M d)
    (hb : Calibrated N β ρ m d) :
    ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ j : Fin N, j ≠ 0 → ∀ k : Frequency,
      |upper d L ^ 2 * (scaledSpectrum N L β ρ m M (upper d L) j k -
        1/(wave M k + upper d L))| ≤ C * height k ^ 4 * (L.val:ℝ)^(-d/2) := by
  obtain ⟨C,hC,hc⟩ := he
  obtain ⟨A,hA,ha⟩ := hn
  obtain ⟨K,hK,hk⟩ := hb
  have := Taylor.factor_pos
  refine ⟨A+C+Taylor.factor/ρ*K+Taylor.factor^2,by positivity,?_⟩
  filter_upwards [hc,ha,hk,(upper_far hd).eventually_ge_atTop 2] with L he ha hb hT j hj k
  have ht : upper d L ∈ Set.Icc (upper d L/4) (upper d L) := ⟨by linarith,le_rfl⟩
  have hu := (ha _ (last_interval hT ht)).2.1
  have ht₀ := upper_pos d L
  refine at_upper ht₀ hρ (wave_nonneg M k) (height_ge k) (Taylor.wave_le M k)
    (origin L β hρ hm M ht₀ hj) ?_ (he _ ht j hj k) (hb j hj) (inverse_bound L hd)
  refine (mul_le_mul_of_nonneg_left hu ht₀.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (linear_bound L hd') hA.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
