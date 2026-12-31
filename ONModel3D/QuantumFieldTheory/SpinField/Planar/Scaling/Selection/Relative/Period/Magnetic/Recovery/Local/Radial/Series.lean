module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.AbelLimit


/-! A bounded sequence gives an analytic scalar generating series
inside the unit interval. The endpoint hypothesis is only convergence
of ordinary partial sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


def ordinary (f : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 s)

def series (v : ℕ → E) (t : ℝ) := ∑' n : ℕ, t^n • v n

def coefficients (v : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (v n)

theorem series_eq (v : ℕ → E) : series v = (coefficients v).sum := by
  funext t
  unfold series FormalMultilinearSeries.sum coefficients
  exact tsum_congr fun n => by simp [ContinuousMultilinearMap.mkPiRing_apply]

theorem analytic [CompleteSpace E] {v : ℕ → E} {r : ℝ≥0} {C : ℝ}
    (h : ∀ n : ℕ, ‖v n‖ * (r:ℝ)^n ≤ C) {t : ℝ} (ht : |t| < r) :
    AnalyticAt ℝ (series v) t := by
  have hh : (r : ℝ≥0∞) ≤ (coefficients v).radius :=
    (coefficients v).le_radius_of_bound C fun n => by
      rw [coefficients,ContinuousMultilinearMap.norm_mkPiRing]
      exact h n
  rw [series_eq]
  apply (coefficients v).analyticOnNhd
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs]
  exact lt_of_lt_of_le (by rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff ((abs_nonneg t).trans_lt ht)).mpr ht) hh

theorem ordinary.bounded (h : ordinary f s) : ∃ C, ∀ n, ‖f n‖ ≤ C := by
  have hs : Tendsto f atTop (𝓝 0) := by
    unfold ordinary at h
    have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
    simp only [Function.comp_def,sum_range_succ,add_sub_cancel_left,sub_self] at ht
    exact ht
  exact (Metric.isBounded_range_of_tendsto _ hs).exists_norm_le.imp fun _ h n => h _ (Set.mem_range_self n)

theorem ordinary.analytic (h : ordinary f s) :
    AnalyticOnNhd ℝ (series f) (Set.Ico 0 1) := by
  obtain ⟨C,hC⟩ := h.bounded
  intro t ht
  exact Radial.analytic (r := 1) (C := C) (by simpa using hC)
    (by simpa only [NNReal.coe_one,abs_of_nonneg ht.1] using ht.2)

theorem ordinary.limit (h : ordinary f s) :
    Tendsto (series f) (𝓝[<] 1) (𝓝 s) := by
  have ht := Real.tendsto_tsum_powerSeries_nhdsWithin_lt h
  exact ht.congr (fun x => tsum_congr fun i => (mul_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
