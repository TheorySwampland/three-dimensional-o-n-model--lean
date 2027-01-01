module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Continuous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exhaust the original chart by a smooth family of physical windows and pass to the actual derivative at the uncut test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

open Critical Stress.Fixed
open Optics (Whole intensity result)
open Equator.Quiet.Profile.Insertion (Frame)

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a q w l : ℕ → ℝ} {C d h T : ℝ} {φ : ℝ → ℝ}
    (h₀ : Cloud.Route u F ν a q w l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hx : Mixed.Scalar u (Cloud.time F) (Reference.reading F a))
    (hd : 2 ≤ d)

open Equator.Quiet.Profile.Insertion (cut cut_mem cut_one cut_zero cut_smooth)
variable {f : Point 2 → ℝ}
def truncate (f : Point 2 → ℝ) (s : ℝ) (x : Point 2) := f x * cut 1 (s • x)

theorem truncate_le (f : Point 2 → ℝ) (s : ℝ) (x : Point 2) : |truncate f s x| ≤ |f x| := by
  rw [truncate,abs_mul,abs_of_nonneg (cut_mem ..).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (cut_mem ..).2

theorem truncate_test (hf : Vanishes z f) (s : ℝ) : Vanishes z (truncate f s) := by
  obtain ⟨B,hB⟩ := hf.1.2
  exact ⟨⟨hf.1.1.mul ((cut_smooth 1).comp (contDiff_const_smul s)),
    B,fun x => (truncate_le f s x).trans (hB x)⟩,by simp [truncate,hf.2.1],
    by simp [truncate,hf.2.2]⟩

theorem truncate_confined (f : Point 2 → ℝ) {s : ℝ} (hs : 0 < s) :
    Confined (truncate f s) := by
  refine ⟨4/s,fun x hx => ?_⟩
  have he : 4*1 ≤ ‖s • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,mul_one,mul_comm]
    exact (div_le_iff₀ hs).mp hx
  rw [truncate,cut_zero one_pos he,mul_zero]

include h₀ hρ hd

theorem exhaust (hT : 0 < T) (hz : z ≠ 0) (hf : SmoothTest f) :
    Tendsto (fun s : ℝ => Cap.slope (unitField (result A φ d) d) d T z (truncate f s))
      (𝓝[>] 0) (𝓝 (Cap.slope (unitField (result A φ d) d) d T z f)) := by
  have hd' : d ≠ 0 := by linarith only [hd]
  have he (g : Point 2 → ℝ) : Cap.slope (unitField (result A φ d) d) d T z g =
      Variation.slope (result A φ d) (background (-(log T/d))) g z := by
    unfold Cap.slope Variation.slope
    exact congrArg (fun j : ℝ → ℝ => deriv j 0)
      (funext fun t => Motion.profile_eq _ hd' hT z g t)
  simp_rw [he]
  obtain ⟨B,hB⟩ := hf.2
  have hm : ContDiff ℝ ∞ (Function.uncurry (truncate f)) :=
    (hf.1.comp contDiff_snd).mul ((cut_smooth 1).comp (contDiff_fst.smul contDiff_snd))
  have hv := base_round (-(log T/d))
  have ht := Variation.slope_continuous h₀ A hρ (Optics.whole hd hv) (Optics.smooth hv)
    (K := univ) (Y := fun _ => z) continuousOn_const (fun _ _ => hz)
    (V := truncate f) (hm.of_le (by simp)) (fun s _ y => (truncate_le _ _ _).trans (hB y))
  have hj := (continuousOn_univ.mp ht).tendsto 0
  have hq : truncate f 0 = f := by
    funext x
    rw [truncate,zero_smul,cut_one one_pos (by simp),mul_one]
  rw [hq] at hj
  exact hj.mono_left nhdsWithin_le_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
