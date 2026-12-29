module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weighted continuity, uniform bounds and the affine derivative formula for endpoint jets -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Poisson
open scoped ContDiff

theorem jet_profile (hq : 0 < q) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ i j : ℕ, i+j ≤ 2 → ∀ a, |a| < δ → ∀ s,
      ContinuousAt (Function.uncurry (profile q (jet q g i j))) (a,s) ∧
      ‖profile q (jet q g i j) a s‖ ≤ C ∧
      (i+j ≤ 1 → ∀ {A S : ℝ → ℝ} {u : ℝ}, A u = a → S u = s →
        ContDiff ℝ 1 A → ContDiff ℝ 1 S →
        HasDerivAt (fun t => profile q (jet q g i j) (A t) (S t))
          ((q * deriv S u / 2) • profile q (jet q g i j) a s +
            (deriv A u • profile q (jet q g (i+1) j) a s +
             deriv S u • profile q (jet q g i (j+1)) a s)) u) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q/2)
  have hk' : q < 2*(k:ℝ) := by linarith only [hk]
  obtain ⟨δ,hδ,C,hC,h⟩ := jets q hg hc k
  refine ⟨δ,hδ,1+C*‖(tail_mem hq hk').toLp _‖,by positivity,?_⟩
  intro i j hij a ha s
  have hz := h i j hij
  have ht : Continuous (jet q g i j a) :=
    continuous_iff_continuousAt.mpr (fun t => (hz _ ha t).1.comp
      (show ContinuousAt (fun y => (a,y)) t by fun_prop))
  refine ⟨profile_continuous hq hk' _ hδ hC (fun a ha s =>
    ⟨(hz a ha s).1,(hz a ha s).2.1⟩) ha,?_,?_⟩
  · exact (log_bound hq hk' _ ht (fun y => (hz a ha y).2.1) s).trans
      (le_add_of_nonneg_left zero_le_one)
  intro hij' A S u hu hv hA hS
  subst a s
  refine profile_deriv hq hk' (jet q g i j) (jet q g (i+1) j) (jet q g i (j+1)) hδ hC ?_ hA hS ha
  intro a ha s
  have hv := h (i+1) j (by omega) a ha s
  have hw := h i (j+1) (by omega) a ha s
  exact ⟨(hz _ ha s).1,hv.1,hw.1,(hz _ ha s).2.1,hv.2.1,hw.2.1,
    fun he hf hd hd' => (hz _ ha s).2.2 he hf hd hd'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
