module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Interpolate
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gap

/-! Integrate the normalized response while strengthening a local family
of edges. The upper bound uses the original covariances on that same family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open MeasureTheory PhaseDiagram PhaseDiagram.XY
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

def width (δ : ℝ) : ℝ := 2^δ - 1

variable {δ : ℝ}

theorem width_pos (hδ : 0 < δ) : 0 < width δ :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)

theorem width_le_one (hδ' : δ < 1) : width δ ≤ 1 := by
  have ht := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hδ'.le
  rw [Real.rpow_one] at ht
  unfold width
  linarith

variable {I E : Type} [Fintype I] [Fintype E] (q : E → Charge I) {A d : E → ℝ}

/-- Partition ratio between the strengthened and the original graph. -/
theorem partition_raise (A : E → ℝ) (hd : ∀ e, 0 ≤ d e) (hδ : 0 < δ) (hδ' : δ < 1) :
    XY.partition q (A + width δ • d) 1 / XY.partition q A 1 ≤ Real.exp (∑ e, d e) := by
  have he : decrease (A + width δ • d) d (width δ) = A := by
    funext e
    simp [decrease]
  have h := partition_le_exp q (A + width δ • d) hd 1
    (show width δ ∈ Set.Icc (0:ℝ) 1 from ⟨(width_pos hδ).le,width_le_one hδ'⟩)
  rw [he] at h
  exact (div_le_iff₀ (XY.partition_pos ..)).mpr h

variable {D : ℝ}

theorem increment (ha : ∀ e, d e ≤ A e) (hd : ∀ e, 0 ≤ d e)
    (hδ : 0 < δ) (hδ' : δ < 1) (p : Charge I)
    (hb : ∀ e, d e ≠ 0 → mark (XY.fourier q A) p (q e) ≤ D) :
    XY.fourier q (A + width δ • d) p - XY.fourier q A p ≤
      width δ * ((∑ e, d e) * (Real.exp (∑ e, d e) ^ 2 * D ^ (1-δ))) := by
  let B := A + width δ • d
  have he (u : ℝ) : decrease B d u = (A - d) + (1 + width δ - u) • d := by
    funext e
    simp only [decrease,B,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he' : decrease B d (width δ) = A := by
    rw [he,add_sub_cancel_right,one_smul,sub_add_cancel]
  have hi : IntervalIntegrable (fun u => ∑ e, Graph.term q B d p u e) volume 0 (width δ) :=
    (continuous_finsetSum _ fun e _ => Graph.continuous_term q B d p e).intervalIntegrable _ _
  let K := Real.exp (∑ e, d e) ^ 2 * D ^ (1-δ)
  have hw := (width_pos hδ).le
  have hg := Graph.total q B d p (width δ)
  rw [he'] at hg
  rw [← hg]
  refine (intervalIntegral.integral_mono_on (g := fun _ => (∑ e, d e) * K) hw hi
    (continuous_const.intervalIntegrable _ _) ?_).trans_eq ?_
  · intro u hu
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Graph.term,he]
    by_cases hd' : d e = 0
    · simp only [hd',zero_mul,le_refl]
    have h₁ : 1 ≤ 1 + width δ - u := le_sub_iff_add_le.mpr (add_le_add_right hu.2 _)
    have h₂ : 1 + width δ - u ≤ 2 ^ δ := by
      rw [width]
      linarith only [hu.1]
    have hp := mark_interpolate q (A := A-d) (fun i => sub_nonneg.mpr (ha i)) hd
      hδ hδ' h₁ h₂ p (q e)
    rw [sub_add_cancel] at hp
    exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mark_nonneg q (fun i => (hd i).trans (ha i)) _ _)
        (hb e hd') (sub_nonneg.mpr hδ'.le)) (sq_nonneg _))) (hd e)
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end
