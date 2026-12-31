module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change of optical length has the same coefficient at
every aperture. On a shrinking interval the physical secant
therefore has the calibrated speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent

open Filter MeasureTheory Real Set Stress.Fixed Reference
open Equator.Quiet.Profile.Insertion (Frame)
open Critical NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C s t : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ}

theorem increment_eq (G : Frame) (b a s t : ℝ) :
    (G.coefficient b t - G.coefficient b s)/a = increment G a t - increment G a s := by
  unfold Frame.coefficient increment
  ring

theorem secant {G : Frame} (hν : IsFreeBoundaryState betaChi G.ν) (a b s t : ℝ) :
    ∃ p : ℝ, |p-s| ≤ |t-s| ∧
      (G.coefficient b t - G.coefficient b s)/a = speed G a p * (t-s) := by
  let f := fun d : ℝ => s + d*(t-s)
  let k := fun d => speed G a (f d) * (t-s)
  have hd (d) : HasDerivAt (increment G a ∘ f) (k d) d := by
    have hh : HasDerivAt f (t-s) d := by
      simpa [f] using (((hasDerivAt_id' d).mul_const (t-s)).const_add s)
    exact (increment_deriv hν a (f d)).comp d hh
  obtain ⟨d,hd',he⟩ := exists_hasDerivAt_eq_slope (increment G a ∘ f) k zero_lt_one
    (continuous_iff_continuousAt.mpr fun d => (hd d).continuousAt).continuousOn (fun d _ => hd d)
  refine ⟨f d,?_,?_⟩
  · rw [show f d - s = d*(t-s) by unfold f; ring,abs_mul,abs_of_pos hd'.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hd'.2.le
  rw [increment_eq]
  simpa only [Function.comp_apply,show f 0 = s by simp [f],show f 1 = t by unfold f; ring,
    sub_zero,div_one] using he.symm

variable {b : ℕ → ℝ} (h : Cloud.Route u F ν a r x l C φ)

include h

theorem finite_change (hv : Tendsto v u (𝓝 s)) (hw : Tendsto w u (𝓝 t)) :
    Tendsto (fun i => ((F i).coefficient (b i) (w i) - (F i).coefficient (b i) (v i))/a i)
      u (𝓝 (shiftValue φ 1 * (t-s))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j,hj,hj'⟩ := ((h.calibration.coefficient _ _ hv _ (half_pos he)).and
    (h.calibration.coefficient _ _ hw _ (half_pos he))).exists
  filter_upwards [hj,hj'] with i hi hi'
  rw [increment_eq,← increment_eq _ (exp (-j)),sub_div,Real.dist_eq]
  rw [Real.dist_eq] at hi hi'
  rw [abs_lt] at hi hi' ⊢
  constructor <;> linarith only [hi.1,hi.2,hi'.1,hi'.2]

theorem moving_change {δ : ℕ → ℝ}
    (hv : Tendsto v u (𝓝 s)) (hw : Tendsto w u (𝓝 s))
    (ht : Tendsto (fun i => (w i-v i)/δ i) u (𝓝 t)) :
    Tendsto (fun i => ((F i).coefficient (b i) (w i) - (F i).coefficient (b i) (v i))/a i/δ i)
      u (𝓝 (shiftValue φ 1 * t)) := by
  choose p hp he using fun i => secant (G := F i)
    (by rw [h.setup.state]; exact h.setup.free) (a i) (b i) (v i) (w i)
  have hd := (hw.sub hv).abs
  rw [sub_self,abs_zero] at hd
  have hh := squeeze_zero (fun i => abs_nonneg (p i-v i)) hp hd
  have hx : Tendsto p u (𝓝 s) := by
    have hh' : Tendsto (fun i => p i-v i) u (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact hh
    simpa only [sub_add_cancel,zero_add] using hh'.add hv
  refine ((h.calibration.derivative _ _ hx).mul ht).congr fun i => ?_
  rw [he,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
