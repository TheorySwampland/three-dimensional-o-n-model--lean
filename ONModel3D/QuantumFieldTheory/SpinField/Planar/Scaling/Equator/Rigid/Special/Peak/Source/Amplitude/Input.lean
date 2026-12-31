module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Near.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded range of amplitudes gives uniform control of the
fields, their optical lengths and all local Hölder constants.
Only a density envelope is imposed outside the two marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Optics (window Whole)
open Expansion (affine)
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Critical
open scoped Topology

structure Input (B H : ℝ) (f L : Point 2 → ℝ) (y : Point 2) : Prop where
  smooth : ContDiff ℝ 1 f
  continuous : Continuous L
  size : 1 ≤ H
  bound : ∀ z, f z ∈ Icc 0 (B * Decay.density z)
  length : ∀ z, ‖z‖ ≤ 2 → |L z| ≤ H
  varies : ∀ p ∈ ({0,y} : Set (Point 2)), ∀ z, dist z p ≤ 1 →
    ∀ x, dist x z ≤ 1 → |f x - f z| ≤ H * dist x z

variable {B H t b σ : ℝ} {f L : Point 2 → ℝ} {y : Point 2}

theorem scale (f : Point 2 → ℝ) (t : ℝ) : affine f f t = (1+t) • f := by
  rw [add_smul,one_smul,affine]

theorem window_scale (f : Point 2 → ℝ) (t : ℝ) (i : ℕ) :
    window ((1+t) • f) i = affine (window f i) (window f i) t := by
  rw [← scale,Surface.window_affine]

namespace Input

variable (h : Input B H f L y)

include h

theorem large : 0 ≤ H := zero_le_one.trans h.size

theorem field (ht : |t| ≤ 1) (z : Point 2) :
    affine f f t z ∈ Icc 0 (2*B * Decay.density z) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  rw [scale,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact ⟨mul_nonneg (by linarith only [h₁]) (h.bound z).1,
    mul_le_mul (by linarith only [h₂]) (h.bound z).2 (h.bound z).1 (by norm_num)⟩

theorem full (hB : 0 < B) (ht : |t| ≤ 1) : Whole (affine f f t) := by
  have hc := h.smooth.continuous
  exact ⟨2*B,by positivity,⟨one_pos,le_rfl⟩,by positivity,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,(hc.add (hc.const_smul t)).measurable,
    fun z => (abs_of_nonneg (h.field ht z).1).trans_le (h.field ht z).2⟩

theorem holder (hσ : σ ∈ Ioc (0:ℝ) 1) (ht : |t| ≤ 1)
    {p z q : Point 2} (hp : p ∈ ({0,y} : Set (Point 2))) (hz : dist z p ≤ 1)
    (hq : dist q z ≤ 1) : |affine f f t q - affine f f t z| ≤ 2*H * dist q z ^ σ := by
  have hs := abs_le.mp ht
  rw [scale,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ 1+t by linarith only [hs.1]),mul_assoc]
  refine mul_le_mul (by linarith only [hs.2]) ((h.varies _ hp _ hz _ hq).trans ?_)
    (abs_nonneg _) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ h.large
  rcases (dist_nonneg (x := q) (y := z)).eq_or_lt with he|he
  · rw [← he,zero_rpow hσ.1.ne']
  exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_ge he hq hσ.2)

theorem regular (hσ : σ ∈ Ioc (0:ℝ) 1) (ht : |t| ≤ 1)
    {p z : Point 2} (hp : p ∈ ({0,y} : Set (Point 2))) (hz : dist z p ≤ 1)
    (hb : 34*b ≤ 1) {i : ℕ} (hi : ‖p‖+2 ≤ i) :
    Cloud.Regular (affine (window f i) (window f i) t) z σ (2*H) b := by
  rw [← Surface.window_affine]
  intro q hq
  have h₁ := norm_le_norm_sub_add z p
  have h₂ := norm_le_norm_sub_add q z
  rw [← dist_eq_norm] at h₁ h₂
  rw [window,window,cut_one (by positivity) (by linarith only [h₁,h₂,hz,hq,hb,hi]),
    cut_one (by positivity) (by linarith only [h₁,hz,hi]),mul_one,mul_one]
  exact h.holder hσ ht hp hz (hq.trans hb)

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
