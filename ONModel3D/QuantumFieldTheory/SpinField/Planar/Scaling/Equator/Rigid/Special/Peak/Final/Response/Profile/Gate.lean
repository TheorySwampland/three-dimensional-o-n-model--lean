module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass local estimates through the cutoff without imposing any
regularity beyond its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}


def gatePrice (K D : ℝ) := (1+K*243)*D

theorem Local.gate (h : Local w W D f) (ho : Optics.Constants F.ν K)
    (hf : 1 ≤ w.f) (hW : 0 ≤ W)
    (ht : ∀ y z, dist z y ≤ 1 → W z ≤ 243*W y) :
    (∀ y, |cut w.f y * f y| ≤ D*W y) ∧
    (∀ y z, dist z y ≤ 1 →
      |cut w.f z*f z - cut w.f y*f y| ≤ gatePrice K D * W y * dist z y^(1/8:ℝ)) := by
  have hd := h.positive
  have hk := zero_le_one.trans ho.price.1
  have hw := zero_lt_one.trans_le hf
  have hb (y : Point 2) : |cut w.f y| ≤ 1 :=
    (abs_of_nonneg (cut_mem ..).1).trans_le (cut_mem ..).2
  refine ⟨fun y => ?_,fun y z he => ?_⟩
  · rcases le_total ‖y‖ (4*w.f) with hy|hy
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb y)).trans (h.value y hy)
    rw [cut_zero hw hy,zero_mul,abs_zero]
    exact mul_nonneg hd (hW y)
  have hc := ho.edges _ hw z y
  rw [← dist_eq_norm] at hc
  have hh := hc.trans (mul_le_mul (div_le_self hk hf) (Chart.unit_slope he) dist_nonneg hk)
  have hs := mul_nonneg hd (hW y)
  have hu := rpow_nonneg (dist_nonneg (x := z) (y := y)) (1/8:ℝ)
  have h₁ : (1*(D*W y) + K*(D*W y))*dist z y^(1/8:ℝ) ≤
      gatePrice K D*W y*dist z y^(1/8:ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hu
    unfold gatePrice
    linarith only [mul_nonneg hk hs]
  rcases le_total ‖y‖ (4*w.f) with hy|hy
  · rcases le_total ‖z‖ (4*w.f) with hz|hz
    · exact (Optics.product (hb z) (h.value y hy) (h.change y z hy hz he) hh).trans h₁
    rw [cut_zero hw hz] at hh ⊢
    rw [zero_sub,abs_neg] at hh
    rw [zero_mul,zero_sub,abs_neg,abs_mul]
    refine (mul_le_mul hh (h.value y hy) (abs_nonneg _) (mul_nonneg hk hu)).trans ?_
    exact le_trans (le_of_eq (by ring : K*dist z y^(1/8:ℝ)*(D*W y) =
      K*(D*W y)*dist z y^(1/8:ℝ)))
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by simpa using hs)) hu).trans h₁)
  rw [cut_zero hw hy] at hh ⊢
  rw [sub_zero] at hh
  rw [zero_mul,sub_zero]
  rcases le_total ‖z‖ (4*w.f) with hz|hz
  · rw [abs_mul]
    have hl := (h.value z hz).trans (mul_le_mul_of_nonneg_left (ht y z he) hd)
    refine (mul_le_mul hh hl (abs_nonneg _) (mul_nonneg hk hu)).trans ?_
    unfold gatePrice
    linarith only [mul_nonneg hs hu]
  rw [cut_zero hw hz,zero_mul,abs_zero]
  exact le_trans (mul_nonneg (add_nonneg (by simpa using hs) (mul_nonneg hk hs)) hu) h₁

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
