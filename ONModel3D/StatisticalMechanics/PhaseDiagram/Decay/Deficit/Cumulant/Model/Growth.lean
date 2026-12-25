module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Reading

/-! The moments of a centred reading grow linearly in units of the standard deviation of its
envelope, (P2) and (P3) of research/phase-diagram/work/deficit-merge.md together. The even orders
are Source.reading_growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open Source (lengths ampForm)

variable {N : ℕ+} {i j k : Fin N}

/-- A spin with the square length `t` in the plane of the first two components. -/
def tilt (hi : k ≠ i) (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : Spin N :=
  ⟨WithLp.toLp 2 fun l => if l = i then √t else if l = k then √(1 - t) else 0, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hi, mem_univ k⟩),
      sum_eq_zero fun l hl => ?_]
    · simp only [ite_true, hi, ite_false]
      rw [Real.sq_sqrt h.1, Real.sq_sqrt (by linarith [h.2])]
      ring
    · have h1 := mem_erase.1 hl
      have h2 := mem_erase.1 h1.2
      simp [h1.1, h2.1]⟩

theorem tilt_length (hi : k ≠ i) (hj : k ≠ j) (hij : i ≠ j) (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    (tilt hi t h).val i ^ 2 + (tilt hi t h).val j ^ 2 = t := by
  simp only [tilt, ite_true, hij.symm, hj.symm, ite_false]
  rw [Real.sq_sqrt h.1]; ring

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {w : Site →₀ ℝ}
  {F : SpinConfiguration N → ℝ}

theorem exists_third (h : Setting β ν i j) : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
  have h1 : 1 < #((univ : Finset (Fin N)).erase i) := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have := h.lower; omega
  obtain ⟨k, hk, hkj⟩ := exists_mem_ne h1 j
  exact ⟨k, (mem_erase.1 hk).1, hkj⟩

/-- The even moments of a centred reading. -/
theorem even_growth (h : Setting β ν i j) (hF : Envelope i j w F)
    (h0 : ∫ σ, F σ ∂ν.toMeasure = 0) {m : ℕ} (hm : 1 ≤ m) :
    ∫ σ, F σ ^ (2 * m) ∂ν.toMeasure ≤
      (320 * (2 * m : ℕ) * √(ampForm ν w.support w i j)) ^ (2 * m) := by
  classical
  obtain ⟨k, hi, hj⟩ := exists_third h
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let lift (u : ↥w.support → ℝ) : SpinConfiguration N := fun x =>
    if hx : x ∈ w.support then
      if hu : u ⟨x, hx⟩ ∈ Set.Icc (0:ℝ) 1 then tilt hi _ hu else tilt hi 0 hz
    else tilt hi 0 hz
  have hl (u : ↥w.support → ℝ) (hu : u ∈ Set.Icc (0 : ↥w.support → ℝ) 1) (x : ↥w.support) :
      amp i j x (lift u) = u x - 2 / N := by
    have h1 : u x ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1 x, hu.2 x⟩
    simp only [amp, lift, x.2, dite_true, h1]
    rw [tilt_length hi hj h.ne]
  have e (σ : SpinConfiguration N) :
      F (lift (lengths i j (fun x : ↥w.support => x.val) σ)) = F σ := by
    have h1 := hF.le (lift (lengths i j (fun x : ↥w.support => x.val) σ)) σ
    have h2 : ∑ x ∈ w.support, w x * |amp i j x (lift (lengths i j
        (fun x : ↥w.support => x.val) σ)) - amp i j x σ| = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [hl _ (Source.lengths_mem h.ne σ) ⟨x, hx⟩]
      simp [lengths, amp]
    rw [h2] at h1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  have h1 := Source.reading_growth (S := w.support) (v := w) (f := fun u => F (lift u)) h hF.nonneg
    (fun u hu v hv => by
      refine (hF.le _ _).trans (le_of_eq ?_)
      rw [← sum_coe_sort w.support]
      refine sum_congr rfl fun x _ => ?_
      rw [hl u hu x, hl v hv x, sub_sub_sub_cancel_right])
    (by simpa only [e] using h0) hm
  simpa only [e] using h1

/-- (P2) and (P3): the moments of a centred reading. -/
theorem reading_moment (h : Setting β ν i j) (hF : Envelope i j w F)
    (h0 : ∫ σ, F σ ∂ν.toMeasure = 0) {b : ℝ} (hb : 0 ≤ b)
    (hw : ampForm ν w.support w i j ≤ b ^ 2) {p : ℕ} (hp : 1 ≤ p) :
    ∫ σ, |F σ| ^ p ∂ν.toMeasure ≤ (640 * p * b) ^ p := by
  have hs : √(ampForm ν w.support w i j) ≤ b := Real.sqrt_le_iff.2 ⟨hb, hw⟩
  have hT : Tame F := lip_tame ⟨w, hF, le_rfl⟩
  have h1 := mean_pow_le (μ := ν.toMeasure) (hT.abs.pow p) 2
  have h2 (σ : SpinConfiguration N) : |(|F σ| ^ p)| ^ 2 = F σ ^ (2 * p) := by
    rw [abs_pow, abs_abs, ← pow_mul, mul_comm p 2, (even_two_mul p).pow_abs]
  simp only [h2] at h1
  rw [abs_of_nonneg (integral_nonneg fun σ => by positivity)] at h1
  refine le_of_sq_le_sq (h1.trans ((even_growth h hF h0 hp).trans ?_)) (by positivity)
  rw [← pow_mul, mul_comm p 2]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  calc 320 * ((2 * p : ℕ) : ℝ) * √(ampForm ν w.support w i j) ≤ 320 * ((2 * p : ℕ) : ℝ) * b := by
        gcongr
    _ = _ := by push_cast; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
