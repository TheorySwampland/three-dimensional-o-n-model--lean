module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Pass a sequence of nonnegative clocks to a limit law. Convergence of all moments supplies the tightness and prevents any loss of a fixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology

variable {μ : ℕ → Measure ℝ} {ρ : Measure ℝ} {L : ℕ → ℝ} {𝒰 : Ultrafilter ℕ} {i j : ℕ} {R t : ℝ}

/-- A bounded continuous cut of a nonnegative power. -/
def cut (j : ℕ) (R : ℝ) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun t => max 0 (min ((max t 0)^j) R)) (by fun_prop) |R| fun t => by
    rw [Real.norm_of_nonneg (le_max_left ..)]
    exact max_le (abs_nonneg R) ((min_le_right ..).trans (le_abs_self R))

theorem cut_nonneg (j : ℕ) (R t : ℝ) : 0 ≤ cut j R t := le_max_left ..

theorem cut_eq (hR : 0 ≤ R) (ht : 0 ≤ t) : cut j R t = min (t^j) R := by
  change max 0 (min ((max t 0)^j) R) = _
  rw [max_eq_left ht,max_eq_right (le_min (by positivity) hR)]

theorem cut_gap (hR : 0 < R) (ht : 0 ≤ t) :
    t^j - (t^j)^2/R ≤ cut j R t ∧ cut j R t ≤ t^j := by
  rw [cut_eq hR.le ht]
  refine ⟨?_,min_le_left ..⟩
  have hp : 0 ≤ t^j := by positivity
  rcases le_total (t^j) R with h|h
  · rw [min_eq_left h]
    exact sub_le_self _ (by positivity)
  rw [min_eq_right h,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hR]
  nlinarith only [h,hR,hp]

theorem nonneg_ae (h : μ i (Iio 0) = 0) : ∀ᵐ t ∂μ i, 0 ≤ t := by
  rw [ae_iff]
  simp only [not_le]
  exact h

theorem cut_reading [IsFiniteMeasure (μ i)] (h : μ i (Iio 0) = 0)
    (hi : ∀ j, Integrable (fun t => t^j) (μ i)) (hR : 0 < R) :
    (∫ t, t^j ∂μ i) - (∫ t, t^(j*2) ∂μ i)/R ≤ ∫ t, cut j R t ∂μ i ∧
      (∫ t, cut j R t ∂μ i) ≤ ∫ t, t^j ∂μ i := by
  have hc := (cut j R).integrable (μ i)
  constructor
  · rw [← integral_div,← integral_sub (hi j) ((hi _).div_const R)]
    exact integral_mono_ae ((hi j).sub ((hi _).div_const R)) hc
      ((nonneg_ae h).mono fun t ht => by
        simpa only [pow_mul] using (cut_gap (j := j) hR ht).1)
  exact integral_mono_ae hc (hi j) ((nonneg_ae h).mono fun t ht => (cut_gap hR ht).2)

theorem moments_pass [IsFiniteMeasure ρ] (hρ : ρ (Iio 0) = 0)
    (h : ∀ j : ℕ, ∀ R : ℝ, 0 < R → L j - L (j*2)/R ≤ ∫ t, cut j R t ∂ρ ∧
      (∫ t, cut j R t ∂ρ) ≤ L j) (j : ℕ) :
    Integrable (fun t => t^j) ρ ∧ (∫ t, t^j ∂ρ) = L j := by
  have hn : ∀ᵐ t ∂ρ, 0 ≤ t := nonneg_ae (μ := fun _ => ρ) (i := 0) hρ
  have hm : ∀ᵐ t ∂ρ, 0 ≤ t^j := hn.mono fun t ht => by positivity
  have hs : (∫⁻ t, ENNReal.ofReal (t^j) ∂ρ) ≤ ENNReal.ofReal (L j) := by
    have hf : (∫⁻ t, ENNReal.ofReal (t^j) ∂ρ) ≤
        ∫⁻ t, liminf (fun n : ℕ => ENNReal.ofReal (cut j (n+1) t)) atTop ∂ρ := by
      refine lintegral_mono_ae (hn.mono fun t ht => ?_)
      refine le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [eventually_ge_atTop ⌈t^j⌉₊] with n hn
      rw [cut_eq (by positivity) ht,min_eq_left]
      exact (Nat.ceil_le.mp hn).trans (by linarith)
    refine hf.trans ((lintegral_liminf_le fun n : ℕ =>
      (cut j (n+1)).continuous.measurable.ennreal_ofReal).trans ?_)
    refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((cut j (n+1)).integrable ρ)
      (.of_forall fun t => cut_nonneg ..)]
    exact ENNReal.ofReal_le_ofReal (h j _ (by positivity)).2
  have hi : Integrable (fun t => t^j) ρ :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal hm).mpr (hs.trans_lt ENNReal.ofReal_lt_top)⟩
  have hL : 0 ≤ L j := (integral_nonneg fun t => cut_nonneg ..).trans (h j 1 one_pos).2
  refine ⟨hi,le_antisymm ?_ ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hm (by fun_prop)]
    exact ENNReal.toReal_le_of_le_ofReal hL hs
  have ht : Tendsto (fun n : ℕ => L j - L (j*2)/((n:ℝ)+1)) atTop (𝓝 (L j)) := by
    simpa only [mul_one_div,mul_zero,sub_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L (j*2)) |>.const_sub (L j)
  refine le_of_tendsto ht (.of_forall fun n : ℕ => (h j ((n:ℝ)+1) (by positivity)).1.trans ?_)
  exact integral_mono_ae ((cut j _).integrable ρ) hi
    (hn.mono fun t ht => (cut_gap (by positivity : 0 < (n:ℝ)+1) ht).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
