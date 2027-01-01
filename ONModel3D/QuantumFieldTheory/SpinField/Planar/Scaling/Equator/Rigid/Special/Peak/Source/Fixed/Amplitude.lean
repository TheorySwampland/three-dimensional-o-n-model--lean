module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Amplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual angular window has a fixed cost on the buffered
annulus. The same aperture can be used on the doubled patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
open Final.Raw (reading)
variable {D U R E a : ℝ}

open Final.Raw.Angular (magnitude)

theorem side_double (hk : 1 ≤ K) : ∃ A, Side K A ∧ Side K (2*A) := by
  obtain ⟨d,h⟩ := side hk
  refine ⟨d/2,⟨half_pos h.positive,le_trans ?_ h.aligned⟩,by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (half_le_self h.positive.le) (by norm_num))
    (zero_le_one.trans (size_large hk))

theorem amplitudes (n : ℝ) (hk : 1 ≤ K) (ha : Side K A) :
    ∃ U > (0:ℝ), amplitude n K A U := by
  obtain ⟨C,hC,hc⟩ := Final.Raw.Angular.window_bound
  have hp := zero_lt_one.trans_le hk
  have hs := zero_lt_one.trans_le (size_large hk)
  refine ⟨C*(size K^6*K*1*K),by positivity,?_⟩
  intro t s u h x e hh
  have he := e.patch ha hh
  refine ⟨_,⟨?_,?_⟩,hc he n⟩
  · have hf := he.fast
    have hy := he.curve
    have hD := D_pos hy.le (patch A t s u h x).center
    unfold magnitude
    positivity
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hj := e.curvature
  have hv := zero_lt_one.trans_le e.speed.1
  change (exp t*J s x u)^6 * s * exp (-t) * ‖x‖ / D s x ≤ _
  refine (div_le_self (by positivity) e.dilation.1).trans ?_
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr e.time.1)
  exact mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hv.le e.speed.2 6) e.curve.2
    hj.le (by positivity)) ht (exp_pos _).le (by positivity)) e.location.2
      (norm_nonneg _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
