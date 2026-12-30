module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Result
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-! Near a primary law the logarithmic slope converges and its
derivative vanishes. The log-length offset can converge on a finer
filter than the visits themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical Critical.Interaction NonGaussian
open Stress.Fixed.Construction.Response (mesh)
open Equator.Quiet.Profile (width width_pos width_exp law_width gain gain_moving smooth smooth_limit
  bump bump_smooth bump_compact bump_deriv_zero bump_deriv_support codim slope_limit)
open Selection.Speed (spacing)
open scoped ContDiff

private theorem moment :
    (∫ v, deriv (deriv bump) v) = 0 ∧ (∫ v, deriv (deriv bump) v * v) = 0 := by
  have hd := (contDiff_infty_iff_deriv.mp bump_smooth).2
  have hc := hd.continuous
  have ht := hd.continuous_deriv (by simp)
  constructor
  · exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun v => (hd.differentiable (by simp) v).hasDerivAt)
      (ht.integrable_of_hasCompactSupport bump_compact.deriv.deriv)
      (hc.integrable_of_hasCompactSupport bump_compact.deriv)
  · have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun v : ℝ => v) (v := deriv bump) (u' := fun _ => 1) (v' := deriv (deriv bump))
      (fun v _ => hasDerivAt_id v) (fun v _ => (hd.differentiable (by simp) v).hasDerivAt)
      ((continuous_id.mul ht).integrable_of_hasCompactSupport bump_compact.deriv.deriv.mul_left)
      ((continuous_const.mul hc).integrable_of_hasCompactSupport bump_compact.deriv.mul_left)
      ((continuous_id.mul hc).integrable_of_hasCompactSupport bump_compact.deriv.mul_left)
    simp only [one_mul, bump_deriv_zero, neg_zero] at h
    exact (integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)).trans h

private theorem shifted {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {P : X} {F : Set X} {Y : ℝ → X} {f : ℝ → Z} {z : Z}
    (h : Peak.Curvature.FixedShift Y F) (hP : P ∈ F)
    (hf : ∀ v : ℕ → ℝ, Tendsto v atTop atTop → Tendsto (Y ∘ v) atTop (𝓝 P) →
      Tendsto (f ∘ v) atTop (𝓝 z))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (hY : Tendsto (Y ∘ t) atTop (𝓝 P))
    {l : Filter ℕ} (hl : l ≤ atTop) {a : ℕ → ℝ} {r : ℝ} (ha : Tendsto a l (𝓝 r)) :
    Tendsto (fun i => f (t i + a i)) l (𝓝 z) := by
  have hx : Tendsto (fun v : ℕ × ℝ => f (t v.1 + v.2)) (atTop ×ˢ 𝓝 r) (𝓝 z) := by
    refine tendsto_iff_seq_tendsto.mpr fun w hw => ?_
    have h₁ := tendsto_fst.comp hw
    have h₂ := tendsto_snd.comp hw
    exact hf (fun i => t (w i).1 + (w i).2) ((ht.comp h₁).atTop_add h₂)
      (h _ (ht.comp h₁) P hP (hY.comp h₁) _ r h₂)
  exact hx.comp ((tendsto_id.mono_left hl).prodMk ha)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ : ℝ} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ primaryLaws ν S p) (hs : Scales P Δ)
    (ht : Tendsto t atTop atTop)
    (hY : Tendsto ((law ν S (probeUnit ν S p) ∘ spacing) ∘ t) atTop (𝓝 P))
include hν hS hp hP ht hY

theorem primary_mesh :
    Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P) := by
  have hh : Tendsto (fun i => log (width (t i)) - t i) atTop (𝓝 0) := by
    have h := (width_exp.comp ht).log one_ne_zero
    rw [log_one] at h
    refine h.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [log_div (Nat.cast_ne_zero.mpr (width_pos _).ne') (exp_pos _).ne', log_exp]
  refine (primary_shift hν hS hp _ ht P hP hY _ 0 hh).congr fun i => ?_
  rw [law_width (width_pos _), add_sub_cancel]

variable {l : Filter ℕ} (hl : l ≤ atTop) {a : ℕ → ℝ} {r : ℝ}
include hs hl

theorem gain_along (hr : 0 < r) (ha : Tendsto a l (𝓝 r)) :
    Tendsto (fun i => gain ν (t i) (a i)) l (𝓝 (r ^ (-(3 - Δ)))) := by
  have hm := primary_mesh hν hS hp hP ht hY
  have h : Tendsto (fun v : ℕ × ℝ => gain ν (t v.1) v.2)
      (atTop ×ˢ 𝓝 r) (𝓝 (r ^ (-(3 - Δ)))) := by
    refine tendsto_iff_seq_tendsto.mpr fun w hw => ?_
    have h₁ := tendsto_fst.comp hw
    exact gain_moving hν hS hp hP.1 hs (ht.comp h₁) (hm.comp h₁) hr (tendsto_snd.comp hw)
  exact h.comp ((tendsto_id.mono_left hl).prodMk ha)

omit hl in
private theorem fixed_slope :
    Tendsto (fun i => (codim ν (t i), drift ν (t i))) atTop (𝓝 (3 - Δ, (0 : ℝ))) := by
  have hm := primary_mesh hν hS hp hP ht hY
  have hc := ((slope_limit hν hS hp hP.1 hs ht hm).div_const 2).const_add 3
  rw [show (3 : ℝ) + -(2 * Δ) / 2 = 3 - Δ by ring] at hc
  have hsupp (v : ℝ) (hv : 1 < |v|) : deriv (deriv bump) v = 0 := by
    have he : deriv bump =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv] with y hy
      exact bump_deriv_support hy
    rw [he.deriv_eq, deriv_const]
  have hd := (smooth_limit hν hS hp hP.1 hs ht hm
    ((contDiff_infty_iff_deriv.mp bump_smooth).2.continuous_deriv (by simp))
    bump_compact.deriv.deriv moment.1 hsupp).div_const 2
  rw [moment.2, mul_zero, zero_div] at hd
  exact hc.prodMk_nhds hd

theorem slope_along (ha : Tendsto a l (𝓝 r)) :
    Tendsto (fun i => (codim ν (t i + a i), drift ν (t i + a i))) l (𝓝 (3 - Δ, (0 : ℝ))) := by
  exact shifted (f := fun x => (codim ν x, drift ν x)) (primary_shift hν hS hp) hP
    (fun _ hx hy => fixed_slope hν hS hp hP hs hx hy) ht hY hl ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
