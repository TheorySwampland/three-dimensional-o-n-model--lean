module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Jet
public import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform Taylor remainders when the base table varies. The majorant
uses the joint summability of all terms in the change of origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Asymptotics Meet
open scoped Topology NNReal ENNReal

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {p : FormalMultilinearSeries ℝ E T} {r s : ℝ≥0}

theorem shifted_bound (hr : (r : ℝ≥0∞) + s < p.radius) :
    ∃ C ≥ (0 : ℝ), ∀ x : E, ‖x‖ ≤ r → ∀ n, ‖p.changeOrigin x n‖ * (s : ℝ) ^ n ≤ C := by
  let B (n : ℕ) := ∑' j : Σ i : ℕ, {t : Finset (Fin (n+i)) // t.card = i},
    ‖p (n+j.1)‖₊ * r ^ j.1 * s ^ n
  obtain ⟨h, hh⟩ := NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ hr)
  refine ⟨((∑' n, B n : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ?_⟩
  intro x hx n
  have hx' : ‖x‖₊ ≤ r := hx
  have hu : (‖x‖₊ : ℝ≥0∞) < p.radius :=
    (ENNReal.coe_le_coe.mpr hx').trans_lt ((le_add_right le_rfl).trans_lt hr)
  have hb : B n ≤ ∑' j, B j := hh.le_tsum n (fun _ _ => bot_le)
  have he : ‖p.changeOrigin x n‖₊ * s ^ n ≤ B n := by
    apply (mul_le_mul_of_nonneg_right (p.nnNorm_changeOrigin_le n hu) (by positivity)).trans
    rw [← NNReal.tsum_mul_right]
    exact Summable.tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' _) (by positivity))
        (by positivity)) ((p.changeOriginSeries_summable_aux₂ hu n).mul_right _) (h n)
  simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm] using NNReal.coe_le_coe.mpr (he.trans hb)

variable [CompleteSpace T] {W : E → T} {a : E} {R : ℝ≥0∞}

private theorem shifted_tail (h : HasFPowerSeriesOnBall W p a R) (hs : 0 < (s : ℝ))
    (hr : (r : ℝ≥0∞) + s < R) {C : ℝ} (hC : 0 ≤ C)
    {x v : E} (hx : ‖x - a‖ ≤ r) (hv : ‖v‖ ≤ (s : ℝ) / 2)
    (hc : ∀ n, ‖p.changeOrigin (x-a) n‖ * (s : ℝ) ^ n ≤ C) (n : ℕ) :
    ‖W (x + v) - (p.changeOrigin (x-a)).partialSum n v‖ ≤
      (2 * C / (s : ℝ) ^ n) * ‖v‖ ^ n := by
  have hx' : (‖x - a‖₊ : ℝ≥0∞) ≤ r := ENNReal.coe_le_coe.mpr hx
  have hv' : (‖v‖₊ : ℝ≥0∞) ≤ s := ENNReal.coe_le_coe.mpr
    (show ‖v‖ ≤ (s : ℝ) by linarith only [hs, hv])
  have hq := h.changeOrigin (y := x - a) (hx'.trans_lt ((le_add_right le_rfl).trans_lt hr))
  rw [add_sub_cancel] at hq
  have hvb : v ∈ Metric.eball (0 : E) (R - ‖x-a‖₊) := by
    rw [mem_eball_zero_iff, lt_tsub_iff_right, add_comm]
    exact (add_le_add hx' hv').trans_lt hr
  have hb (j : ℕ) :
      ‖p.changeOrigin (x-a) j (fun _ => v)‖ ≤ C * (‖v‖ / (s : ℝ)) ^ j := by
    have hl : ‖p.changeOrigin (x-a) j (fun _ => v)‖ ≤ ‖p.changeOrigin (x-a) j‖ * ‖v‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p.changeOrigin (x-a) j).le_opNorm (fun _ => v)
    apply hl.trans
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hs _), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
  have hvh : ‖v‖ / (s : ℝ) ≤ 1 / 2 := (div_le_iff₀ hs).mpr (by linarith only [hv])
  have hr' : ‖v‖ / (s : ℝ) < 1 := hvh.trans_lt (by norm_num)
  rw [norm_sub_rev]
  apply (norm_sub_le_of_geometric_bound_of_hasSum hr' hb (hq.hasSum hvb) n).trans
  calc
    _ ≤ C * (‖v‖ / (s : ℝ)) ^ n / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hvh])
    _ = _ := by rw [div_pow]; ring

theorem moving_expansion {ι : Type*} {l : Filter ι} {u : ι → E}
    (h : HasFPowerSeriesOnBall W p a R) (hu : Tendsto u l (𝓝 a)) :
    BoundedCoeff l (fun i => p.changeOrigin (u i - a)) ∧
    ∀ v : ι → E, Tendsto v l (𝓝 0) → ∀ k,
      (fun i => W (u i + v i) - jet (fun j => p.changeOrigin (u j - a)) k v i)
        =O[l] fun i => ‖v i‖ ^ (k+1) := by
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  obtain ⟨s, hs, hs'⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr'
  have hr₀ : 0 < (r : ℝ) := ENNReal.coe_pos.mp hr
  have hs₀ : 0 < (s : ℝ) := hs
  obtain ⟨C, hC, hc⟩ := shifted_bound (hs'.trans_le h.r_le)
  have ht := (hu.sub_const a).norm
  rw [sub_self, norm_zero] at ht
  constructor
  · intro n
    apply IsBigO.of_bound (C / (s : ℝ) ^ n)
    filter_upwards [ht.eventually_le_const hr₀] with i hi
    rw [norm_one, mul_one, le_div_iff₀ (pow_pos hs₀ _)]
    exact hc _ hi n
  intro v hv k
  apply IsBigO.of_bound (2 * C / (s : ℝ) ^ (k+1))
  have hv' := hv.norm
  rw [norm_zero] at hv'
  filter_upwards [ht.eventually_le_const hr₀, hv'.eventually_le_const (half_pos hs₀)] with i hi hi'
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖v i‖ ^ (k+1))]
  exact shifted_tail h hs₀ hs' hC hi hi' (hc _ hi) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
