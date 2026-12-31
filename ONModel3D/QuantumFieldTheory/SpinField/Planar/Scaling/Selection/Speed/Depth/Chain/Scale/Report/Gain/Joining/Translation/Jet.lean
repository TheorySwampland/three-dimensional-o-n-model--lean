module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Removal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real Taylor coefficients at the base parameter and restoration of one nonconstant weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset

def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ := ((k.factorial:ℂ)⁻¹)*iteratedDeriv k f 0

def jet (f : ℂ → ℂ) (k : ℕ) : ℝ := (coeff f k).re

def RealNear (f : ℂ → ℂ) : Prop := ∀ᶠ t : ℝ in 𝓝 0, (f t).im = 0

variable {f g : ℂ → ℂ}

theorem RealNear.deriv (h : RealNear f) (hf : AnalyticAt ℂ f 0) :
    RealNear (deriv f) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
  filter_upwards [h.eventually_nhds,ht.eventually hf.eventually_analyticAt] with t h₁ h₂
  have hc := (h₂.differentiableAt.hasDerivAt.const_mul Complex.I).real_of_complex
  have he : (fun u : ℝ => (Complex.I * f u).re) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [h₁] with u hu
    simp [hu]
  have := hc.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)
  simpa [Complex.I_mul_re] using this

theorem RealNear.im (h : RealNear f) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    (coeff f k).im = 0 := by
  have hi (k : ℕ) : RealNear (iteratedDeriv k f) ∧ AnalyticAt ℂ (iteratedDeriv k f) 0 := by
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact ⟨h,hf⟩
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ⟨ih.1.deriv ih.2,ih.2.deriv⟩
  have h₀ := (hi k).1.self_of_nhds
  rw [Complex.ofReal_zero] at h₀
  simp [coeff,Complex.mul_im,h₀]

theorem coeff_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    coeff (f - g) k = coeff f k - coeff g k := by
  unfold coeff
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,mul_sub]

theorem jet_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    jet (f + g) k = jet f k + jet g k := by
  unfold jet coeff
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt,mul_add,Complex.add_re]

theorem jet_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) (k : ℕ) :
    jet (∑ i ∈ s, F i) k = ∑ i ∈ s, jet (F i) k := by
  unfold jet coeff
  rw [iteratedDeriv_sum (fun i hi => (hf i hi).contDiffAt),Finset.mul_sum,Complex.re_sum]

theorem coeff_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    coeff (f*g) k = ∑ i ∈ range (k+1), coeff f i * coeff g (k-i) := by
  unfold coeff
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : (k.choose i:ℂ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hi' : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hl : ((k-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k-i)
  field_simp
  grind

theorem jet_restore (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hr : RealNear g) (h₀ : g 0 = 0) (k : ℕ) :
    jet (f*g) k = ∑ l ∈ range k, jet g (k-l)*jet f l := by
  rw [jet,coeff_mul hf hg,sum_range_succ,Nat.sub_self,
    show coeff g 0 = 0 by simp [coeff,h₀],mul_zero,add_zero,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re,hr.im hg,mul_zero,sub_zero,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
