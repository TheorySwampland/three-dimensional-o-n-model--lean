module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Balance.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Integrate the scalar identity in time and keep the
averaged, time-independent cutoff error as a difference
of endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Balance

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Peak.Exchange (dilation Joint)
open Elapsed (mask difference)
variable {n h x C D J K H : ℝ} {a : ℝ → ℝ → ℝ}

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f) (hl : 0 < w.L)

def entry (F : Frame) (w : Window) (n h t s : ℝ) :=
  Pole.H F w h t s + (Seam.P F w t s + Seam.B F w n t s)

def totalError (F : Frame) (w : Window) (n h : ℝ) (a : ℝ → ℝ → ℝ) (s : ℝ) :=
  entry F w n h 0 s - entry F w n h 1 s -
    Step.primitive (Step.speed a (Fixed.pressure F w) (Scalar.slope F w)) 1 s

include hν hρ hA hw hl

theorem integrated (n h : ℝ) (ha : Joint x a) (hs : s ∈ Peak.Exchange.band x) :
    totalError F w n h a s =
      (Pole.H F w h 0 s - Pole.H F w h 1 s - ∫ t in (0:ℝ)..1, Phase.averaged F w h t s) +
        ∫ t in (0:ℝ)..1, remainder F w n h a t s := by
  have hp := (exp_pos _).trans_le hs.1
  have hm := (Phase.averaged_continuous hν hρ hA hw h hp.le hl).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hr := (((Scalar.joint hν hρ hA hw x).2.2).section_time hs).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hd := (Elapsed.regular hν hρ hA hw hp n).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  obtain ⟨h₁,h₂⟩ := Fixed.joint hν hρ hA hw x
  have hv := ((Step.speed_joint ha h₁ h₂).section_time hs).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have he : (∫ t in (0:ℝ)..1, Scalar.rate F w t s) = Seam.P F w 1 s - Seam.P F w 0 s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Seam.P F w t s)
      (fun t _ => Scalar.time_derivative hν hρ hA hw t hp) hr
  have hb : (∫ t in (0:ℝ)..1, delay F w n t s) = Seam.B F w n 1 s - Seam.B F w n 0 s :=
    (Elapsed.difference_eq hν hρ hA hw hp n).symm
  have hk : IntervalIntegrable (fun t => delay F w n t s) volume 0 1 := hd
  unfold totalError entry remainder Step.primitive
  rw [intervalIntegral.integral_sub ((hm.sub hr).sub hk) hv,
    intervalIntegral.integral_sub (hm.sub hr) hk,intervalIntegral.integral_sub hm hr,he,hb]
  ring

theorem price (ha : Joint x a) (hs : s ∈ Peak.Exchange.band x)
    (hp : |Pole.H F w h 0 s - Pole.H F w h 1 s -
      ∫ t in (0:ℝ)..1, Phase.averaged F w h t s| ≤ C)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |Diagonal.residual F w n h t s| ≤ D)
    (he : ∀ t ∈ Icc (0:ℝ) 1, |annulus F w n t s - a t s| ≤ J) :
    |totalError F w n h a s| ≤ C+(D+J) := by
  rw [integrated hν hρ hA hw hl n h ha hs]
  refine (abs_add_le ..).trans (add_le_add hp ?_)
  rw [← Real.norm_eq_abs]
  have hh : ∀ t ∈ uIoc (0:ℝ) 1, ‖remainder F w n h a t s‖ ≤ D+J := by
    rw [uIoc_of_le zero_le_one]
    intro t ht
    have hi := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs,point hν hρ hA hw ((exp_pos _).trans_le hs.1)]
    exact (abs_add_le ..).trans (add_le_add (hd t hi) (he t hi))
  simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hh

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
