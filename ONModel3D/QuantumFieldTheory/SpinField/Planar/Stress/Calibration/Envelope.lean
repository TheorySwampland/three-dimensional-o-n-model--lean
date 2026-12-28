module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Reference

/-!
# Bounds for every already calibrated reference

The maximum defining a prediction bound is attained at an integer radius.
A maximizing radius far from the support can be estimated by the same
comparison at that radius. The finite initial part is negligible by slow
variation. In particular the moving comparison will hold for any reference
whose reading is eventually positive and slowly varying.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace PredictionBound

variable {ε M : ℝ} {X : Observable} {r n k : ℕ}

/-- A full envelope bound also controls every initial subinterval. -/
theorem prefix_bound (h : PredictionBound ε r n X M) (hn : 0 < n) (hk : k ≤ n) :
    PredictionBound ε r k X (((n : ℝ) / k) ^ ε * M) := by
  refine ⟨mul_nonneg (by positivity) h.nonneg, fun i hr hi => ?_⟩
  have hu := mul_le_mul_of_nonneg_left (h.bound i hr (hi.trans hk))
    (show 0 ≤ ((n : ℝ) / k) ^ ε by positivity)
  rwa [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    mul_comm ((n : ℝ) / k), div_mul_div_cancel₀ (by exact_mod_cast hn.ne')] at hu

/-- A bound for an initial subinterval, expressed in the units of a later endpoint. -/
theorem earlier (h : PredictionBound ε r k X M) (hk : 0 < k)
    (n i : ℕ) (hr : r ≤ i) (hi : i ≤ k) :
    ((i : ℝ) / n) ^ ε * ((i : ℝ) ^ 3 * prediction X i) ≤ ((k : ℝ) / n) ^ ε * M := by
  have hu := mul_le_mul_of_nonneg_left (h.bound i hr hi)
    (show 0 ≤ ((k : ℝ) / n) ^ ε by positivity)
  rwa [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    mul_comm ((k : ℝ) / n), div_mul_div_cancel₀ (by exact_mod_cast hk.ne')] at hu

/-- A maximizing radius controls all terms of the finite envelope. -/
theorem exists_max (ε : ℝ) (X : Observable) (hn : r ≤ n) :
    ∃ k, r ≤ k ∧ k ≤ n ∧
      PredictionBound ε r n X (((k : ℝ) / n) ^ ε * ((k : ℝ) ^ 3 * prediction X k)) := by
  let f := fun k : ℕ => ((k : ℝ) / n) ^ ε * ((k : ℝ) ^ 3 * prediction X k)
  obtain ⟨k, hk, htop⟩ := Finset.exists_max_image (Finset.Icc r n) f
    ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  obtain ⟨hrk, hkn⟩ := Finset.mem_Icc.mp hk
  exact ⟨k, hrk, hkn, mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (prediction_nonneg X k)),
    fun i hi hi' => htop i (Finset.mem_Icc.mpr ⟨hi, hi'⟩)⟩

/-- A maximizing radius for the whole interval also maximizes its own prefix. -/
theorem prefix_last (hr : 0 < k) (hk : k ≤ n)
    (h : PredictionBound ε r n X (((k : ℝ) / n) ^ ε * M)) :
    PredictionBound ε r k X M := by
  have ht := h.prefix_bound (hr.trans_le hk) hk
  rwa [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ (by exact_mod_cast hr.ne'),
    div_self (by exact_mod_cast (hr.trans_le hk).ne'), Real.one_rpow, one_mul] at ht

end PredictionBound

/-- In the units of the right endpoint, no late scale carries more than a
constant multiple of that endpoint's slow factor. -/
theorem Slow.weighted_upper {w : ℕ → ℝ} (hs : Slow w) (hp : ∀ n, 0 < w n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n, k ≤ n →
      ((k : ℝ) / n) ^ ε * w k ≤ 2 ^ ε * w n := by
  filter_upwards [hs.potter_lower hp hε, eventually_gt_atTop 0] with k h hk n hkn
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  rw [Real.div_rpow (by positivity) (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm _ (w k), mul_assoc]
  exact h n hkn

/-- Finite initial terms are eventually below the measured factor. -/
theorem Slow.initial_le {w : ℕ → ℝ} (hs : Slow w) (hp : ∀ n, 0 < w n)
    {ε : ℝ} (hε : 0 < ε) (s : ℕ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ((s : ℝ) / n) ^ ε * M ≤ w n := by
  have hlim : Tendsto (fun n : ℕ => ((s : ℝ) / n) ^ ε * M / w n) atTop (𝓝 0) := by
    have h₀ := (hs.tendsto_rpow_neg_div hp hε).const_mul ((s : ℝ) ^ ε * M)
    rw [mul_zero] at h₀
    refine h₀.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity)]
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact ((div_lt_one (hp n)).mp hn).le

/-- An arbitrary fixed observable with a positive slowly varying antipodal
reading obeys the same reference bound as a wide six-pair template. -/
theorem FiniteComparison.prediction_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ ε C : ℝ} {c : Part} {w : ℕ → ℝ} {r : ℕ} {X : Observable}
    (hf : FiniteComparison ν Δ c ε C) (hε : 0 < ε)
    (hr : 0 < r) (hX : Admissible c X) (hsup : DependsOn X (box r : Set Site))
    (hp : ∀ n, 0 < w n) (hs : Slow w) (he : w =ᶠ[atTop] antipodal ν Δ c X) :
    ∀ᶠ n : ℕ in atTop,
      PredictionBound ε r n X ((1 + 2 * |C| * 2 ^ ε) * w n) := by
  obtain ⟨K, hK, step⟩ := hf (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop (K * r)).and (he.and (hs.weighted_upper hp hε)))
  have hrN : r ≤ N := (Nat.le_mul_of_pos_left _ hK).trans (hN N le_rfl).1
  obtain ⟨M, hM⟩ := PredictionBound.exists_bound ε r N X
  filter_upwards [eventually_ge_atTop N, hs.initial_le hp hε N M] with n hn hm
  obtain ⟨k, hrk, hkn, hh⟩ := PredictionBound.exists_max ε X (hrN.trans hn)
  refine hh.mono ?_
  rcases le_total k N with hk | hk
  · have hv := (hM.earlier (hr.trans_le hrN) n k hrk hk).trans hm
    exact hv.trans (le_mul_of_one_le_left (hp n).le (le_add_of_nonneg_right (by positivity)))
  · obtain ⟨h₁, h₂, h₃⟩ := hN k hk
    have hlast := PredictionBound.prefix_last (hr.trans_le hrk) hkn hh
    have hv := (step r hr k h₁ X hX hsup _ hlast k le_rfl (by omega)).2
    rw [← h₂, abs_of_pos (hp k)] at hv
    have hu : (k : ℝ) ^ 3 * prediction X k ≤ 2 * |C| * w k := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (hp k).le]
    calc
      _ ≤ ((k : ℝ) / n) ^ ε * (2 * |C| * w k) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (2 * |C|) * (((k : ℝ) / n) ^ ε * w k) := mul_left_comm _ _ _
      _ ≤ (2 * |C|) * (2 ^ ε * w n) :=
        mul_le_mul_of_nonneg_left (h₃ n hkn) (by positivity)
      _ ≤ (1 + 2 * |C| * 2 ^ ε) * w n := by linarith [hp n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
