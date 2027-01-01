module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first-order error in the multiplier offsets the extra inverse radius in the even estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile (Primitive Count)
open Equator.Quiet.Profile.Insertion (Frame cut dyadicCost dyadicCost_ge)
open Source.Lattice (Window)
open Source.Insertion (coefficient)

namespace Near

variable {F : Frame} {w : Window} {B H G K r d l M a q p C L u v : ℝ}
    {g : Primitive.Control} {f ω : Point 2 → ℝ}
    {W X J : Site → ℝ} {i : Fin 3} {n : ℕ} {c : Point 2}

theorem absolute (h : F.Radial r W) (hr : 0 < r) (hu : 128 ≤ r*exp F.t)
    (hK : 0 ≤ K) (hx : ∀ z, ‖F.position z‖ ∈ Icc r (2*r) → |X z| ≤ K) (i : Fin 3) :
    |∑ z ∈ Count.annulus (Count.inner (exp F.t) r), F.ringMoment W i z * X z| ≤
      2*Count.volumeCost*r^4*K := by
  have hb (z : Site) : |F.ringMoment W i z * X z| ≤ 2*r * ((exp F.t)^3)⁻¹ * K := by
    by_cases hz : W z = 0
    · simp only [Frame.ringMoment,hz,zero_mul,abs_zero]
      positivity
    rw [abs_mul]
    exact mul_le_mul (h.moment_le hr i z) (hx z (h.support z hz)) (abs_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun z _ => hb z)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ = ((Count.annulus (Count.inner (exp F.t) r)).card:ℝ) * ((exp F.t)^3)⁻¹ * (2*r*K) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (Count.annulus_volume (exp_pos _) hu)
      (by positivity : 0 ≤ 2*r*K)).trans_eq (by ring)

theorem minor (h : F.RadialWindow n r d W) (hr : 0 < r) (hd : r ≤ d)
    (hu : 128 ≤ r*exp F.t) (hp : 0 < p) (hK : 0 ≤ K) (hj : Minor F 1 c J)
    (hx : ∀ s ∈ Icc r d, ∀ z, ‖F.position z‖ ∈ Icc s (2*s) → |X z| ≤ K*s^(-5+p))
    (i : Fin 3) :
    |∑ z ∈ box n, F.ringMoment W i z * (J z * X z)| ≤
      4*Count.volumeCost*K * dyadicCost p * d^p := by

  have hv := Count.volumeCost_pos
  refine h.series hr hd hu (by positivity) hp i ?_
  intro s hs w hw
  have hs' := hr.trans_le hs.1
  have hk := hu.trans (mul_le_mul_of_nonneg_right hs.1 (exp_pos _).le)
  have hh (z) (hz : ‖F.position z‖ ∈ Icc s (2*s)) :
      |J z * X z| ≤ 2*s*(K*s^(-5+p)) := by
    have h₁ := div_le_self (norm_nonneg (F.position z))
      (show 1 ≤ 1*depth c by rw [one_mul]; exact depth_one c)
    rw [abs_mul]
    exact mul_le_mul (((hj z).trans (min_le_right ..)).trans (h₁.trans hz.2))
      (hx s hs z hz) (abs_nonneg _) (by positivity)
  refine (absolute hw hs' hk (by positivity) hh i).trans_eq ?_
  have he : s^(5:ℕ)*s^(-5+p) = s^p := by
    rw [← rpow_natCast,← rpow_add hs']
    norm_num
  rw [← he]
  ring

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
