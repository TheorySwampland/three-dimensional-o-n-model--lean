module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Spectrum
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A spectral gap on the true peak band makes the reflected
profile homogeneous at all fixed logarithmic radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Mirror

open Asymptotics Critical Filter MeasureTheory NonGaussian Real Stress.Fixed
open Equator.Peak.Wall (Radial Table Template terminal)
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open scoped Topology

private theorem exact_four_of_gap {η : ℝ} (R : Radial η)
    (hgap : ∀ᵐ D ∂R.μ, |4-D| ≤ η → D = 4) (z : ℝ) :
    R.size z = exp (-(4*z)) * R.size 0 := by
  let := R.finite
  have hs : R.size z ^ 2 = (exp (-(4*z)) * R.size 0) ^ 2 := by
    rw [← R.spectral,mul_pow,← R.initial,mul_comm (exp _ ^ 2),← smul_eq_mul (R.μ.real Set.univ),
      ← integral_const]
    apply integral_congr_ae
    filter_upwards [R.growth.support,hgap] with D hD hd
    rw [hd hD,sq,← exp_add]
    congr 1
    ring
  exact (sq_eq_sq₀ (R.nonneg z) (mul_nonneg (exp_pos _).le (R.nonneg 0))).mp hs

variable {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K γ η : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Measure ℝ}
    {s : ℕ → ℝ} {f : ℝ → ℝ}

theorem profile_four (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (hγ : 0 < γ) (hγξ : γ < ξ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hs : Tendsto s atTop atTop)
    (hp : ∀ i, exponential (signal V) t₀ η (s i) ≤ 2 * signal V (s i))
    (he : ∀ i, error γ (s i) ≤ signal V (s i)) (hρ : IsFiniteMeasure ρ)
    (hσ : ∀ z : ℝ, Integrable (fun D => exp (-(2*z)*D)) ρ ∧
      (∫ D, exp (-(2*z)*D) ∂ρ) = f z ^ 2)
    (hf : ∀ z : ℝ, Tendsto (fun i =>
      Shell.mirror μ (T.X (s i)) (terminal (s i+z)) / signal V (s i)) atTop (𝓝 (f z)))
    (hgap : ∀ᵐ D ∂ρ, |4-D| ≤ η → D = 4) :
    0 < f 0 ∧ (∀ z, f z = exp (-(4*z)) * f 0) ∧
    ∀ z : ℝ, (fun i => Shell.mirror μ (T.X (s i)) (terminal (s i+z)) -
      exp (-(4*z)) * Shell.mirror μ (T.X (s i)) (terminal (s i))) =o[atTop] (signal V ∘ s) := by
  obtain ⟨c,hc',hpeak⟩ := h.peak_unit hμ hc hγ hγξ
  obtain ⟨C,hC,hshift⟩ := h.shift hμ hc
  have hpos (i : ℕ) : 0 < signal V (s i) := (error_pos γ (s i)).trans_le (he i)
  have hnonneg (z : ℝ) : 0 ≤ f z :=
    ge_of_tendsto (hf z) (Eventually.of_forall fun i =>
      div_nonneg (Shell.mirror_nonneg ..) (hpos i).le)
  have hzero : c ≤ f 0 := by
    apply ge_of_tendsto (hf 0)
    filter_upwards [hs.eventually hpeak] with i hi
    rw [add_zero]
    exact hi η hη.1 hη.2 (hp i) (he i)
  let d := log 16
  have hd : 0 ≤ d := log_nonneg (by norm_num)
  have hcap : ∃ A : ℝ, ∀ z : ℝ, f z ≤ A * exp (-(4*z) + η * |z|) := by
    refine ⟨3*C * exp (5*d),?_⟩
    intro z
    let y := z-d
    have hy : y+d = z := sub_add_cancel ..
    have htest : f z ≤ C * exp (-(4*y)) * (2*exp (η*|y|) + 1) := by
      apply le_of_tendsto (hf z)
      filter_upwards [hs.eventually (hshift |y| γ hγ hγξ),hs.eventually_ge_atTop (t₀-y)]
        with i hi ht
      have hw := hi (s i+y) (by rw [add_sub_cancel_left]) (s i+z)
        (show s i+y+d ≤ s i+z by rw [add_assoc,hy])
      rw [add_sub_cancel_left] at hw
      have hu : t₀ ≤ s i+y := sub_le_iff_le_add.mp ht
      have hsignal := (le_exponential hη.1.le (fun _ _ => signal_nonneg ..) h.cap (s i) hu).trans (hp i)
      rw [add_sub_cancel_left,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hsignal
      apply (div_le_iff₀ (hpos i)).mpr
      refine hw.trans ((mul_le_mul_of_nonneg_left (add_le_add hsignal (he i)) (by positivity :
        0 ≤ C * exp (-(4*y)))).trans_eq ?_)
      ring
    have hδ : |y| ≤ |z| + d := (abs_sub z d).trans_eq (by rw [abs_of_nonneg hd])
    have hdist : η*|y| ≤ η*|z| + d := by
      linarith only [mul_le_mul_of_nonneg_left hδ hη.1.le,mul_le_of_le_one_left hd hη.2]
    have h₁ : 1 ≤ exp (η*|y|) := one_le_exp_iff.mpr (mul_nonneg hη.1.le (abs_nonneg _))
    calc
      f z ≤ C * exp (-(4*y)) * (2*exp (η*|y|) + 1) := htest
      _ ≤ (C * exp (-(4*y))) * (3 * exp (η*|y|)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)
      _ = (3*C) * exp (-(4*y) + η*|y|) := by rw [exp_add]; ring
      _ ≤ (3*C) * exp (5*d + (-(4*z) + η*|z|)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by dsimp only [y]; linarith only [hdist]))
          (by positivity)
      _ = _ := by rw [exp_add]; ring
  let R : Radial η := ⟨ρ,f,hρ,hnonneg,fun z => (hσ z).1,fun z => (hσ z).2,hcap⟩
  have hshape (z : ℝ) : f z = exp (-(4*z)) * f 0 := exact_four_of_gap R hgap z
  refine ⟨hc'.trans_le hzero,hshape,fun z => ?_⟩
  have hlim := (hf z).sub ((hf 0).const_mul (exp (-(4*z))))
  rw [hshape z,sub_self] at hlim
  apply isLittleO_of_tendsto (fun i hi => ((hpos i).ne' hi).elim)
  simpa only [Function.comp_apply,add_zero,sub_div,mul_div_assoc] using hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Mirror
end
