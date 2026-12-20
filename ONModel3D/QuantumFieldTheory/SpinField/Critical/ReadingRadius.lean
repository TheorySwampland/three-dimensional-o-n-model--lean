module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ClusterForm
public import NonzeroQFT.EuclideanCutoff

/-! The finite product reading of a compact test is local uniformly
in the cutoff. Distances and radii are converted in the sup norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le
   translateTest translateTest_apply)

variable {N : ℕ+} {n : ℕ} {b : Spacing} {R : ℝ} {d : Site} {v : Point 2}

theorem norm_sample_site (b : Spacing) (x : Site) : ‖latticePoint b.val x‖ = b.val * ‖x‖ := by
  rw [norm_latticePoint,abs_of_pos b.property]
  congr 1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    simpa [latticePoint,Int.norm_eq_abs] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa [latticePoint,Int.norm_eq_abs] using norm_le_pi_norm (latticePoint 1 x) i

def readingRadius (b : Spacing) (R : ℝ) : ℕ := ⌈(R + 1) / b.val⌉₊

theorem site_near_center (hb : b.val ≤ 1) (hd : ‖latticePoint b.val d - v‖ ≤ b.val)
    {x : Site} (hx : ‖latticePoint b.val x - v‖ ≤ R) :
    x ∈ Metric.closedBall d (readingRadius b R) := by
  have he : latticePoint b.val (x - d) =
      (latticePoint b.val x - v) - (latticePoint b.val d - v) := by
    funext i
    simp [latticePoint,mul_sub]
  have h := (norm_sub_le (latticePoint b.val x - v) (latticePoint b.val d - v)).trans
    (add_le_add hx (hd.trans hb))
  rw [← he,norm_sample_site] at h
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact ((le_div_iff₀' b.property).mpr h).trans (Nat.le_ceil _)

theorem word_near_center (ν : ProbabilityMeasure (SpinConfiguration N))
    (hb : b.val ≤ 1) (hd : ‖latticePoint b.val d - v‖ ≤ b.val)
    (r : ℕ) (l : Fin n → Fin N) (f : Test 2 n)
    (hf : ∀ x, f x ≠ 0 → ∀ i, ‖x i - v‖ ≤ R) :
    DependsOn (word ν b r l f) (Metric.closedBall d (readingRadius b R)) := by
  intro σ τ he
  apply Finset.sum_congr rfl
  intro z _
  let u (i : Fin n) := (z i).val
  change wordTerm ν b l f u σ = wordTerm ν b l f u τ
  by_cases hz : f (jointPoint b u) = 0
  · simp only [wordTerm,hz,mul_zero]
  have hu (i) : σ (u i) = τ (u i) := he _ (site_near_center hb hd (hf _ hz i))
  simp only [wordTerm,hu]

theorem word_near_zero (ν : ProbabilityMeasure (SpinConfiguration N))
    (hb : b.val ≤ 1) (r : ℕ) (l : Fin n → Fin N)
    (f : Test 2 n) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    DependsOn (word ν b r l f) (Metric.closedBall 0 (readingRadius b R)) := by
  apply word_near_center ν hb (v := 0) _ r l f
  · intro x hx i
    rw [sub_zero]
    exact (norm_le_pi_norm x i).trans (hf x hx)
  · have he : latticePoint b.val 0 = 0 := by ext; simp [latticePoint]
    simpa only [he,sub_zero,norm_zero] using b.property.le

theorem word_near_translation (ν : ProbabilityMeasure (SpinConfiguration N))
    (hb : b.val ≤ 1) (r : ℕ) (l : Fin n → Fin N)
    (f : Test 2 n) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (v : Point 2) :
    DependsOn (word ν b r l (translateTest (-v) f))
      (Metric.closedBall (translationSite b.val v) (readingRadius b R)) := by
  apply word_near_center ν hb (norm_latticePoint_translationSite_sub_le b.property v)
  intro x hx i
  rw [translateTest_apply] at hx
  simpa only [sub_eq_add_neg] using
    (norm_le_pi_norm (fun j => x j + -v) i).trans (hf _ hx)

theorem readingRadius_bound (hb : b.val ≤ 1) (hR : 0 ≤ R) :
    b.val * (1 + (readingRadius b R : ℝ)) ≤ R + 3 := by
  have hh := Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ R + 1 by positivity) b.property.le)
  have h := mul_lt_mul_of_pos_left hh b.property
  rw [mul_add, mul_div_cancel₀ _ b.property.ne', mul_one] at h
  unfold readingRadius
  linarith

theorem reading_separation (hb : b.val ≤ 1) (hR : 0 ≤ R)
    (hd : ‖latticePoint b.val d - v‖ ≤ b.val) (hv : 8 * (R + 3) ≤ ‖v‖) :
    4 * (1 + (readingRadius b R : ℝ)) ≤ dist 0 d ∧
    300 * (1 + (readingRadius b R : ℝ)) / dist 0 d ≤ 600 * (R + 3) / ‖v‖ := by
  have hr := readingRadius_bound hb hR
  have ht := norm_le_norm_sub_add v (latticePoint b.val d)
  rw [norm_sub_rev,norm_sample_site] at ht
  have hv' : ‖v‖ ≤ 2 * (b.val * dist 0 d) := by rw [dist_zero_left]; linarith
  have hs : 4 * (1 + (readingRadius b R : ℝ)) ≤ dist 0 d := by
    apply le_of_mul_le_mul_left _ b.property
    linarith only [hr,hv',hv]
  have hvp : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
  refine ⟨hs,(div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hs) hvp).mpr ?_⟩
  apply le_of_mul_le_mul_left _ b.property
  linarith only [mul_le_mul_of_nonneg_right hr hvp.le,
    mul_le_mul_of_nonneg_right hv' (show 0 ≤ R + 3 by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
