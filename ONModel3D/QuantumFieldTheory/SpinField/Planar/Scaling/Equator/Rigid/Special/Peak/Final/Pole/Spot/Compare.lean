module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Account for both the volume correction of a rounded grid and two outer cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}


def price (B E : ℝ) := 8*loss B E + 20*mass B E

theorem price_pos (hb : 1 ≤ B) (he : 1 ≤ E) : 0 < price B E := by
  have hu := mass_pos hb he
  have hp := zero_lt_one.trans_le hb
  have hq := zero_lt_one.trans_le he
  unfold price loss
  positivity

theorem compare (hb : Optics.Constants ν B) (g : Optics.Range E s)
    (hd : d ∈ Icc (0:ℝ) (1/2)) (hy : ‖y-x‖ ≤ d*(1+‖x‖)) (t : ℝ)
    {u v : ℝ} (hu : |u| ≤ 8) (huv : |u-v| ≤ 20*d*(1+‖x‖)) :
    |u*gain ν t (chord s y) - v*gain ν t (chord s x)| ≤
      price B E*d*((1+‖x‖)^3)⁻¹ := by
  have hc := change_decay hb g hd hy t
  have hg := value hb g (x := x) (y := x) (by linarith only [norm_nonneg x]) t
  have hd' := hd.1
  have hm := mass_pos hb.price.1 g.one
  have he : |u-v| * |gain ν t (chord s x)| ≤ 20*mass B E*d*((1+‖x‖)^3)⁻¹ := by
    rw [abs_of_pos (gain_pos (chord_pos g.pos.le _))]
    refine (mul_le_mul huv hg (gain_pos (chord_pos g.pos.le _)).le (by positivity)).trans ?_
    rw [show 20*d*(1+‖x‖)*(mass B E * chartDecay x) =
      20*mass B E*d*(chartDecay x*(1+‖x‖)) by ring]
    exact mul_le_mul_of_nonneg_left (decay x) (by positivity)
  rw [show u*gain ν t (chord s y) - v*gain ν t (chord s x) =
    u*(gain ν t (chord s y) - gain ν t (chord s x)) + (u-v)*gain ν t (chord s x) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hu hc (abs_nonneg _) (by norm_num)) he).trans_eq
    (by unfold price; ring)

theorem cutoff {u v r : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) (1/2)) (hr : r ∈ Icc 1 (1+d))
    (h : 12*d*(1+‖x‖) < 1 → u = v) :
    |r^3*u| ≤ 8 ∧ |r^3*u-v| ≤ 20*d*(1+‖x‖) := by
  have hr₀ := zero_le_one.trans hr.1
  have hd' := hd.1
  have he : r ≤ 2 := by linarith only [hr.2,hd.2]
  have hp : r^3 ≤ 8 := (pow_le_pow_left₀ hr₀ he 3).trans_eq (by norm_num)
  have h₁ : r^3-1 ≤ 7*d := by
    rw [show r^3-1 = (r-1)*(r^2+r+1) by ring]
    have hm := pow_le_pow_left₀ hr₀ he 2
    exact (mul_le_mul (by linarith only [hr.2] : r-1 ≤ d)
      (by linarith only [hm,he] : r^2+r+1 ≤ 7) (by positivity) hd').trans_eq (by ring)
  have h₂ : |u-v| ≤ 12*d*(1+‖x‖) := by
    rcases lt_or_ge (12*d*(1+‖x‖)) 1 with hlt|hle
    · rw [h hlt,sub_self,abs_zero]
      positivity
    exact (abs_le.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩ :
      |u-v| ≤ 1).trans hle
  refine ⟨?_,(abs_sub_le _ u _).trans ((add_le_add (b := 7*d) ?_ h₂).trans ?_)⟩
  · rw [abs_of_nonneg (mul_nonneg (pow_nonneg hr₀ _) hu.1)]
    exact (mul_le_of_le_one_right (by positivity) hu.2).trans hp
  · rw [← sub_one_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hr.1)) hu.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (one_le_pow₀ hr.1)) hu.2).trans h₁
  linarith only [hd',mul_nonneg hd' (norm_nonneg x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
