module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Association
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Binary
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FullPair

/-! The comparison for the centered quadratic residual, continuity/small.md,
lines 29–39. The two increasing observables have opposite residuals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Longitudinal.Sparse

variable {N : ℕ+} {r : Spin N → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {t : ℝ} {n : ℕ}

def residual (a x : ℝ) := x^2 - a*x

def slopeBound (a : ℝ) := 2 + |a|

theorem residual_mono (a : ℝ) :
    MonotoneOn (fun x => slopeBound a * x + residual a x) (Set.Icc (0:ℝ) 1) ∧
    MonotoneOn (fun x => slopeBound a * x - residual a x) (Set.Icc (0:ℝ) 1) := by
  constructor
  · intro x hx y hy h
    have hu : 0 ≤ slopeBound a + (x+y-a) := by
      unfold slopeBound
      linarith [le_abs_self a, hx.1, hy.1]
    unfold residual
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hu]
  · intro x hx y hy h
    have hu : 0 ≤ slopeBound a - (x+y-a) := by
      unfold slopeBound
      linarith [neg_le_abs a, hx.2, hy.2]
    unfold residual
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hu]

private def centered (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : Spin N → ℝ) (n : ℕ) (f : ℝ → ℝ) (u : Cell n → ℝ) : ℝ :=
  ((2:ℝ)^n)^(-(5:ℝ)/2) * ∑ i, (1:ℝ) * (f (u i) - ∫ σ, f (r (σ 0)) ∂ν.toMeasure)

private theorem continuous_centered (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : Spin N → ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (centered ν r n f) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((hf.comp (continuous_apply i)).sub continuous_const))

private theorem monotone_centered (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : Spin N → ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc 0 1)) :
    MonotoneOn (centered ν r n f) (Set.Icc 0 1) := by
  intro u hu v hv h
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  simp only [one_mul]
  exact sub_le_sub (hf ⟨hu.1 i, hu.2 i⟩ ⟨hv.1 i,hv.2 i⟩ (h i)) le_rfl

private theorem record_continuous (p : ℝ) (z : Record) :
    Continuous fun x => Longitudinal.Sparse.weight p ((1+x)/3) z := by
  rcases z with _ | (_ | _) <;> simp only [Longitudinal.Sparse.weight] <;> fun_prop

private theorem record_positive {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (z : Record)
    (x : ℝ) (hx : x ∈ Set.Icc 0 1) : 0 < Longitudinal.Sparse.weight p ((1+x)/3) z := by
  rcases z with _ | (_ | _)
  · exact sub_pos.mpr hp.2
  · exact mul_pos hp.1 (by linarith [hx.2])
  · exact mul_pos hp.1 (by linarith [hx.1])

theorem Associated.binary_prediction (h : Associated ν.toMeasure r)
    (hc : Continuous r) (hr : ∀ s, r s ∈ Set.Icc 0 1)
    (ht : 0 < t) (hR : t < (2 : ℝ)^n) (a : ℝ) :
    let D := fullSample ν (residual a ∘ r) n
    let p := cellWeight (binary r) t n
    predictionError ν.toMeasure p D (estimate ν.toMeasure p D) ≤ (slopeBound a)^2 * (9/t^2) := by
  intro D p
  have hd : Continuous (residual a ∘ r) := (show Continuous (residual a) by
    unfold residual; fun_prop).comp hc
  refine le_trans (predictionError_le_of_association ν.toMeasure
    (continuous_cellWeight (continuous_binary hc) t n)
    (cellWeight_nonneg ht hR.le (binary_mem hr)) (sum_cellWeight (binary r) t n)
    (continuous_fullSample ν hc n) (continuous_fullSample ν hd n) (slopeBound a) ?_)
    (mul_le_mul_of_nonneg_left (binary_error_le ν hc hr ht hR.le) (sq_nonneg _))
  intro ω
  let b := t^2 / ((2:ℝ)^n)^2
  have hb : b ∈ Set.Ioo (0:ℝ) 1 := ⟨by unfold b; positivity,
    (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hR ht.le (by decide))⟩
  obtain ⟨ha,hb'⟩ := residual_mono a
  have hp := h (site n) (fun i x => Longitudinal.Sparse.weight b ((1+x)/3) (ω i))
    (fun i => record_continuous b (ω i)) (fun i => record_positive hb (ω i))
    (centered ν r n (fun x => slopeBound a * x + residual a x))
    (centered ν r n (fun x => slopeBound a * x - residual a x))
    (continuous_centered ν r n (by unfold residual; fun_prop))
    (continuous_centered ν r n (by unfold residual; fun_prop))
    (monotone_centered ν r n ha) (monotone_centered ν r n hb')
  change Positive ν.toMeasure (fun σ => p σ ω)
    (fullSample ν (slopeBound a • r + residual a ∘ r) n)
    (fullSample ν (slopeBound a • r - residual a ∘ r) n) at hp
  unfold Positive at hp
  simp only [fullSample_add ν (hc.const_smul _) hd, fullSample_sub ν (hc.const_smul _) hd,
    fullSample_smul] at hp
  exact hp

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
