module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Axial.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average the actual one-step velocity in the logarithmic
length variable. The error is one lattice spacing in that unit.
No positivity or mass normalization of the test is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial

open NonGaussian Real MeasureTheory Set Filter
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Reference (Test)
open scoped Topology ContDiff

variable {ν : State} {N : ℕ} {t v D H : ℝ} {j : ℝ → ℝ}

theorem quadrature_integrable (ν : State) (j : ℝ → ℝ) (t : ℝ) (N : ℕ) :
    Integrable (quadrature ν j t N) :=
  (integrable_finsetSum _ (fun n _ => (mass_integrable ν j t n n).add
    (mass_integrable ν j t n (n+1)))).neg.div_const _

theorem integral_quadrature (h : Test j) (hν : IsFreeBoundaryState betaChi ν)
    (hl : 2 ≤ width (t-1)) (hr : width (t+1) ≤ N) :
    ∫ v, quadrature ν j t N v = smooth ν (deriv j) t := by
  rw [smooth_jump hν h hl hr]
  unfold quadrature
  have hi (n : ℕ) (_ : n ∈ Finset.Ico 2 N) :
      Integrable (fun v => mass ν j t n n v + mass ν j t n (n+1) v) :=
    (mass_integrable ν j t n n).add (mass_integrable ν j t n (n+1))
  rw [integral_div,integral_neg,integral_finsetSum _ hi]
  have he (n : ℕ) (hn : n ∈ Finset.Ico 2 N) :
      (∫ v, mass ν j t n n v + mass ν j t n (n+1) v) = 2*(j (edge t n)*drop ν n) := by
    have hp := (Finset.mem_Ico.mp hn).1
    rw [integral_add (mass_integrable ..) (mass_integrable ..),
      integral_mass ν j t n hp,integral_mass ν j t n (by omega : 2 ≤ n+1),two_mul]
  rw [Finset.sum_congr rfl he,← Finset.mul_sum]
  ring

theorem averaged_slope (h : Test j) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ t, 3 ≤ width (t-2) →
      |smooth ν (deriv j) t - ∫ v, j v * slope ν (width (t-v))| ≤ C * exp (2-t) := by
  obtain ⟨D,hD,p⟩ := priced hν
  obtain ⟨H,hH,hb,hd⟩ := h.bounds
  refine ⟨16*H*(D+D^2),by positivity,fun t ht => ?_⟩
  let N := width (t+2)+1
  let B := 4*H*(D+D^2)*exp (2-t)
  have hl : 2 ≤ width (t-1) := (le_trans (by decide : 2 ≤ 3) ht).trans
    (width_mono (by linarith : t-2 ≤ t-1))
  have hr : width (t+1) ≤ N :=
    (width_mono (by linarith : t+1 ≤ t+2)).trans (Nat.le_succ _)
  rw [← integral_quadrature h hν hl hr,← integral_sub (quadrature_integrable ..)
    (h.sample t (slope ν)),← Real.norm_eq_abs]
  have hi : Integrable ((Icc (-2:ℝ) 2).indicator (fun _ => B)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards with v
    rw [Real.norm_eq_abs]
    rcases le_or_gt |v| 2 with hv|hv
    · rw [indicator_of_mem (show v ∈ Icc (-2:ℝ) 2 from abs_le.mp hv)]
      exact p.quadrature_le hν hD hH.le hb hd
        (ht.trans (width_mono (by linarith only [(abs_le.mp hv).2] : t-2 ≤ t-v)))
        (Nat.lt_succ_of_le (width_mono (by linarith only [(abs_le.mp hv).1] : t-v ≤ t+2))) hv
    have he : quadrature ν j t N v = 0 := by
      rw [quadrature,Finset.sum_eq_zero,neg_zero,zero_div]
      intro n hn
      have hp := (Finset.mem_Ico.mp hn).1
      rw [mass_off h.support hv hp (.inl rfl),mass_off h.support hv (by omega : 2 ≤ n+1) (.inr rfl),
        zero_add]
    rw [he,h.support _ (by linarith only [hv]),zero_mul,sub_zero,abs_zero,
      indicator_of_notMem (show v ∉ Icc (-2:ℝ) 2 from fun h => hv.not_ge (abs_le.mpr h))]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (by norm_num : (0:ℝ) ≤ 2 - -2),smul_eq_mul]
  unfold B
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial
end
