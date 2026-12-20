module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith

/-! Integrated error in the four-overlap comparison of
longitudinal-zero/sparse.md, lines 62–72. The projected exponential
needs a second moment, the residual only its squared deviation from one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integral_overlap_le {G E H : Ω → ℝ} {A B C ε : ℝ} (hG : Integrable G μ)
    (hE : Continuous E) (hH : Continuous H) (he : ∀ x, 0 ≤ E x) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : ∀ x, |G x| ≤ C * (E x * |H x - 1| + ε * E x * (H x + 3)))
    (hA : (∫ x, E x ^ 2 ∂μ) ≤ A) (hB : (∫ x, (H x - 1)^2 ∂μ) ≤ B) :
    (∫ x, G x ∂μ) ≤ C * (Real.sqrt A * Real.sqrt B +
      ε * (Real.sqrt A * Real.sqrt B + 4 * Real.sqrt A)) := by
  have hcs (K : Ω → ℝ) (hK : Continuous K) (hk : ∀ x, 0 ≤ K x) :
      (∫ x, E x * K x ∂μ) ≤ Real.sqrt A * Real.sqrt (∫ x, K x ^ 2 ∂μ) := by
    have htwo : Real.HolderConjugate 2 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hc := integral_mul_le_Lp_mul_Lq_of_nonneg htwo (μ := μ) (f := E) (g := K)
      (ae_of_all _ he) (ae_of_all _ hk) (hE.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hK.memLp_of_hasCompactSupport (.of_compactSpace _))
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _))
  have hm : (∫ x, E x ∂μ) ≤ Real.sqrt A := by
    simpa only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] using
      hcs (fun _ => 1) continuous_const (fun _ => zero_le_one)
  let F x := E x * |H x - 1|
  have hf : (∫ x, F x ∂μ) ≤ Real.sqrt A * Real.sqrt B := by
    have hc := hcs (fun x => |H x - 1|) (hH.sub continuous_const).abs (fun _ => abs_nonneg _)
    simp only [sq_abs] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _))
  have hi : Integrable F μ := (hE.mul (hH.sub continuous_const).abs).integrable_of_hasCompactSupport
    (.of_compactSpace _)
  have hj : Integrable (fun x => 4 * E x) μ :=
    (hE.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul 4
  have hk : Integrable (fun x => ε * (F x + 4 * E x)) μ := (hi.add hj).const_mul ε
  calc
    _ ≤ ∫ x, C * (F x + ε * (F x + 4 * E x)) ∂μ := by
      refine integral_mono hG ((hi.add hk).const_mul C) fun x => ?_
      refine ((le_abs_self _).trans (h x)).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right ?_ _) hC)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε
      change E x * (H x + 3) ≤ E x * |H x - 1| + 4 * E x
      rw [mul_comm 4, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [le_abs_self (H x - 1)]) (he x)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi hk, integral_const_mul, integral_add hi hj,
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hf (mul_le_mul_of_nonneg_left
        (add_le_add hf (mul_le_mul_of_nonneg_left hm (by norm_num))) hε)) hC

theorem tendsto_overlap_bound {ι : Type*} {l : Filter ι} {B ε : ι → ℝ} (A C : ℝ)
    (hB : Tendsto B l (𝓝 0)) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => C * (Real.sqrt A * Real.sqrt (B i) +
      ε i * (Real.sqrt A * Real.sqrt (B i) + 4 * Real.sqrt A))) l (𝓝 0) := by
  have ht := hB.sqrt.const_mul (Real.sqrt A)
  simpa only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] using
    (ht.add (hε.mul (ht.add_const (4 * Real.sqrt A)))).const_mul C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
