module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual positive source has a uniform bound and a local Hölder estimate at every chart position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

theorem unit_slope (hd : dist y z ≤ 1) :
    dist y z ≤ dist y z ^(1/8:ℝ) := by
  by_cases he : y = z
  · rw [he,dist_self]
    exact rpow_nonneg le_rfl _
  exact (rpow_one _).symm.trans_le
    (rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hd (by norm_num))

def plain (K : ℝ) := K^2 * (exp 11)^3

theorem plain_pos (h : 1 ≤ K) : 0 < plain K := by
  have := zero_lt_one.trans_le h
  unfold plain
  positivity

theorem amplitude_le (hr : ρ ∈ Ioc (0:ℝ) 1) : amplitude K ρ ≤ plain K :=
  mul_le_of_le_one_right (by positivity) (rpow_le_one hr.1.le hr.2 (by norm_num))

variable (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
include h s d

theorem source (w : Window) (y : Point 2) :
    |F.source (cut w.f) ω y| ≤ amplitude K ρ * tail L c y := by
  rw [Frame.source,abs_mul,abs_of_nonneg (cut_mem ..).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_mem ..).2).trans (below h s d y)

theorem source_le (w : Window) (y : Point 2) :
    |F.source (cut w.f) ω y| ≤ plain K :=
  (source h s d w y).trans ((mul_le_of_le_one_right
    (amplitude_pos h.price.1 d.unit.1).le (tail_mem d.size c y).2).trans (amplitude_le d.unit))

theorem positive (hw : 1 ≤ w.f) : PositiveSource (F.source (cut w.f) ω) (plain K) := by
  have ht : Continuous ω := by
    simpa only [lengths] using s.continuous d

  have hc : Continuous (fun t => gain F.ν F.t (exp t)) :=
    continuous_iff_continuousAt.mpr fun t => (Source.Insertion.gain_hasDerivAt_exp h.free _ t).continuousAt
  have hf : Continuous (F.source (cut w.f) ω) := (cut_smooth w.f).continuous.mul (hc.comp ht)
  have hk : HasCompactSupport (F.source (cut w.f) ω) :=
    (cut_compact (zero_lt_one.trans_le hw)).mul_right
  exact ⟨⟨hf.integrable_of_hasCompactSupport hk,hk⟩,fun y =>
    ⟨mul_nonneg (cut_mem ..).1 (gain_pos (exp_pos _)).le,(le_abs_self _).trans (source_le h s d w y)⟩⟩

theorem local_price (hw : 1 ≤ w.f) (hd : dist y z ≤ 1) :
    |F.source (cut w.f) ω y - F.source (cut w.f) ω z| ≤
      11*K*(amplitude K ρ*tail L c z)*dist y z^(1/8:ℝ) := by
  have hp := zero_lt_one.trans_le h.price.1
  have hu : |cut w.f y| ≤ 1 := (abs_of_nonneg (cut_mem ..).1).trans_le (cut_mem ..).2
  have he := h.edges _ (zero_lt_one.trans_le hw) y z
  rw [← dist_eq_norm] at he
  have hh := he.trans (mul_le_mul (div_le_self hp.le hw) (unit_slope hd)
    dist_nonneg hp.le)
  exact (Optics.product hu (below h s d z) (variation h s d hd) hh).trans_eq (by ring)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
