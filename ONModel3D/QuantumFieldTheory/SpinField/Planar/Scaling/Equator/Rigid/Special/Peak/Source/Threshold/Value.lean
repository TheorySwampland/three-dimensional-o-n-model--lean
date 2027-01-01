module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Move the probe normalization inside the field before summing
spatial coordinates. The remaining factors are uniformly bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

open Final.Raw (gateAt)
open Final.Raw.Profile (span)
variable {ω g : Point 2 → ℝ} {m d α H E : ℝ}

open Final.Raw (scale_response coordinate driveAt)

theorem value_eq (n ε : ℝ) (F : Frame) (w : Window)
    (hg : probeFactor t s x u • Lattice.direction t s h x u = d • g) :
    value F w t s ε n h u x =
      Cap.window n (atPoint s x)*(exp t*J s x u)^6*d *
        ∑ i, 2*Motion.b t s x i*readWeighted F w (lengthLog t s x u) g
          (gateAt F t s u ε x) i := by
  have h₀ (i : Fin 3) :
      probeFactor t s x u * driveAt F w t s u ε h x i =
      d * readWeighted F w (lengthLog t s x u) g (gateAt F t s u ε x) i := by
    simp only [driveAt,readWeighted,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_left_comm,mul_left_comm d,← scale_response _ _ _ _ _ (probeFactor t s x u),hg,scale_response]
  have he : exp (6*t) = (exp t)^6 := by
    simpa using exp_natCast_mul 6 t
  simp only [value,Lattice.outer,coordinate,he,mul_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (Cap.window n (atPoint s x)*exp t^6*J s x u^6*(2*Motion.b t s x i))*h₀ i

theorem b_bound (e : Bench K t s u x) (i : Fin 3) :
    |2*Motion.b t s x i| ≤ 2*K^2 := by
  have hd : 1 ≤ 4*Motion.D s x := by linarith only [e.dilation.1]
  have hs := e.curvature
  have hk := e.positive
  have hp := zero_lt_one.trans_le hd
  have hv := (div_le_self (show 0 ≤ s*exp (-t) by positivity) hd).trans
    ((mul_le_of_le_one_right hs.le (exp_le_one_iff.mpr (neg_nonpos.mpr e.time.1))).trans e.curve.2)
  have hx : |x i| ≤ K := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans e.location.2
  rw [Motion.b,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos two_pos,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ s*exp (-t)/(4*Motion.D s x)),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hv hx (abs_nonneg _) hk.le) zero_le_two

def total (K C H : ℝ) := ((size K)^6*H)*(3*(2*K^2*(4*C)))

theorem total_pos (hk : 1 ≤ K) (hc : 1 ≤ C) (hH : 0 < H) : 0 < total K C H := by
  have := zero_lt_one.trans_le (size_large hk)
  have := zero_lt_one.trans_le hc
  have := zero_lt_one.trans_le hk
  unfold total
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
