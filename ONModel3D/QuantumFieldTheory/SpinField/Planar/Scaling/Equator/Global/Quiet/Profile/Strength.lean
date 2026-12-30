module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Normal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The source strength tends to the conformal power of the chord. The
convergence holds along moving chords, hence uniformly on every compact
range. The decay of the strength at large chords is one quarter of a
power faster than what the zero-field energy requires. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ : ℝ} {t : ℕ → ℝ}

theorem gain_decay (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t w : ℝ, 1 ≤ w → gain ν t w ≤ C * w^(-(9/4):ℝ) := by
  obtain ⟨C,hC,h⟩ := amp_ratio hν
  refine ⟨C,hC,fun t w hw => ?_⟩
  have hp := zero_lt_one.trans_le hw
  calc
    _ ≤ (w^3)⁻¹ * (C*exp (3/4*log w)) :=
      mul_le_mul_of_nonneg_left (h t (log w) (log_nonneg hw)).2 (by positivity)
    _ = C*(w^(-3:ℝ)*w^(3/4:ℝ)) := by
      rw [show exp (3/4*log w) = w^(3/4:ℝ) by rw [rpow_def_of_pos hp,mul_comm],
        show (w^3)⁻¹ = w^(-3:ℝ) by rw [rpow_neg hp.le]; norm_cast]
      ring
    _ = _ := by rw [← rpow_add hp]; norm_num

private theorem gain_log {w s : ℝ} (hw : 0 < w) : gain ν s w =
    exp (-(3*log w) + ((smooth ν bump s - level ν s) - (smooth ν bump (s+log w) - level ν s))/2) := by
  rw [gain,amp,amp,← exp_sub,exp_add,exp_neg,mul_comm 3,exp_mul,exp_log hw]
  congr 2
  · norm_cast
  · ring

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
include hν hS hp

theorem gain_moving (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    {w : ℕ → ℝ} {v : ℝ} (hv : 0 < v) (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun i => gain ν (t i) (w i)) atTop (𝓝 (v^(-(3-Δ)))) := by
  obtain ⟨C,hC,hlip⟩ := smooth_lipschitz hν
  have hlog := hw.log hv.ne'
  have h₀ := bump_limit hν hS hp hP hs ht hl 0
  simp only [add_zero,mul_zero,neg_zero] at h₀
  have h₁ := bump_limit hν hS hp hP hs ht hl (log v)
  have h₂ : Tendsto (fun i => smooth ν bump (t i+log (w i)) - smooth ν bump (t i+log v)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (show Tendsto (fun i => C*|log (w i)-log v|) atTop (𝓝 0) by
      simpa using ((hlog.sub_const (log v)).abs.const_mul C))
    rw [Real.norm_eq_abs]
    refine (hlip _ _).trans_eq ?_
    rw [add_sub_add_left_eq_sub]
  have h₃ := h₂.add h₁
  rw [zero_add] at h₃
  have h := (Real.continuous_exp.tendsto _).comp (((hlog.const_mul 3).neg).add
    ((h₀.sub h₃).div_const 2))
  have he : exp (-(3*log v) + (0 - -(2*Δ*log v))/2) = v^(-(3-Δ)) := by
    rw [rpow_def_of_pos hv]
    congr 1
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hw.eventually (lt_mem_nhds hv)] with i hi
  rw [gain_log hi]
  simp only [Function.comp_apply]
  congr 1
  ring

theorem gain_uniform (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (W : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in atTop, ∀ w ∈ Icc 1 W, |gain ν (t i) w - w^(-(3-Δ))| ≤ e := by
  by_contra hn
  obtain ⟨φ,hφ,hx⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hx
  choose w hw hbad using hx
  obtain ⟨v,hv,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hw
  have hv' : 0 < v := zero_lt_one.trans_le hv.1
  have hc := (hφ.comp hψ).tendsto_atTop
  have h₁ := gain_moving hν hS hp hP hs (t := t ∘ φ ∘ ψ) (ht.comp hc) (hl.comp hc) hv' hlim
  have h₂ := hlim.rpow_const (p := -(3-Δ)) (Or.inl hv'.ne')
  have h₃ := (h₁.sub h₂).abs
  rw [sub_self,abs_zero] at h₃
  obtain ⟨i,hi⟩ := (h₃.eventually (gt_mem_nhds he)).exists
  exact (hbad (ψ i)).not_gt hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
