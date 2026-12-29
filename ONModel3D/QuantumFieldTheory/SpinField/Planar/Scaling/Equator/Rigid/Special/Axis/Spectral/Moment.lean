module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # First spectral moments of logarithmic profiles -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Poisson
open scoped ContDiff

theorem log_momentum (hq : 0 < q) {k : ℕ} (hk : q < 2*(k:ℝ)) (F : ℝ → ℂ)
    (hf : Continuous F) {C : ℝ} (hC : 0 < C)
    (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^(k+1)) :
    MemLp (fun x : ℝ => (x:ℂ)*spectral q F 0 x) 2 (weight q) := by
  have hk' : q < 2*((k+1:ℕ):ℝ) := by push_cast; linarith only [hk]
  refine ((tail_mem hq hk).const_mul C).of_le
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [positive q,log_apply hq hk' F hf hb 0] with x hx he
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le,he,zero_add,norm_mul,
    Real.norm_of_nonneg hC.le]
  refine (mul_le_mul_of_nonneg_left (envelope F (k+1) hb hx) hx.le).trans ?_
  rw [tail,tail,Real.norm_of_nonneg (by positivity),← div_eq_mul_one_div,← div_eq_mul_one_div,
    ← mul_div_assoc,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (1+x) * C * (1+x)^k := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = _ := by ring

theorem jet_momentum (hq : 0 < q) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    MemLp (fun x : ℝ => (x:ℂ)*profile q (jet q g 0 0) 0 0 x) 2 (weight q) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q/2)
  have hk' : q < 2*(k:ℝ) := by linarith only [hk]
  obtain ⟨δ,hδ,C,hC,h⟩ := jets q hg hc (k+1)
  have hz := h 0 0 (by simp) 0 (by simpa using hδ)
  simp only [profile,mul_zero,zero_div,Real.exp_zero,one_smul]
  refine log_momentum hq hk' _ ?_ hC (fun s => (hz s).2.1)
  exact continuous_iff_continuousAt.mpr fun s =>
    (hz s).1.comp (show ContinuousAt (fun y => ((0:ℝ),y)) s by fun_prop)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
