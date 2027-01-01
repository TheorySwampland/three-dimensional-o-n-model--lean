module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Segment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A direction vanishing at a site can have a shrinking neighborhood deleted without losing its local modulus or the limit seen by moving points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

open Equator.Quiet.Profile.Insertion (cut_smooth)

def trim (g : Point 2 → ℝ) (c : ℝ) (y : Point 2) := g y * (1-cut c y)

theorem trim_le (g : Point 2 → ℝ) (c : ℝ) (y : Point 2) : |trim g c y| ≤ |g y| := by
  rw [trim,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cut_mem _ _).2)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (cut_mem _ _).1)

theorem trim_continuous (hg : Continuous g) (c : ℝ) : Continuous (trim g c) :=
  hg.mul (continuous_const.sub (cut_smooth c).continuous)

def test (g : Point 2 → ℝ) (c : ℕ → ℝ) (i : ℕ) := window (trim g (c i)) i

theorem test_le (g : Point 2 → ℝ) (c : ℕ → ℝ) (i : ℕ) (y : Point 2) :
    |test g c i y| ≤ |window g i y| := by
  rw [test,window,window,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (trim_le ..) (abs_nonneg _)

theorem test_tracks (hu : (u : Filter ℕ) ≤ atTop) (hg : Continuous g) (h₀ : g 0 = 0)
    (hc : Tendsto c u (𝓝 0)) (hp : ∀ᶠ i in u, 0 < c i) : Cloud.tracks u (test g c) g := by
  intro y z hz
  have ht := Optics.window_tracks hu hg y z hz
  by_cases he : y = 0
  · rw [he,h₀] at ht ⊢
    have he' := ht.abs
    rw [abs_zero] at he'
    refine squeeze_zero_norm' ?_ he'
    exact .of_forall fun i => (Real.norm_eq_abs _).trans_le (test_le g c i (z i))
  refine ht.congr' ?_
  have hr := hc.const_mul 4
  rw [mul_zero] at hr
  have hy := norm_pos_iff.mpr he
  filter_upwards [hp,hr.eventually_le_const (half_pos hy),
    hz.norm.eventually_const_le (half_lt_self hy)] with i hi hj hk
  simp only [test,window,trim,cut_zero hi (hj.trans hk),sub_zero,mul_one]

theorem test_varies (hu : (u : Filter ℕ) ≤ atTop) (hg : ContDiff ℝ 1 g)
    {v : ℕ → Point 2} (hv : Tendsto v u (𝓝 y)) (h₀ : ∀ᶠ i in u, g (v i) = 0) :
    Cloud.Varies u (test g c) v := by
  obtain ⟨α,hα,H,hH,R,hR,he⟩ := Optics.window_varies hu hg hv
  refine ⟨α,hα,H,hH,R,hR,?_⟩
  filter_upwards [he,h₀] with i hi hj z hz
  have hh : test g c i (v i) = 0 := by simp [test,window,trim,hj]
  have hk : window g i (v i) = 0 := by simp [window,hj]
  rw [hh,sub_zero]
  have ho := hi z hz
  rw [hk,sub_zero] at ho
  exact (test_le ..).trans ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
