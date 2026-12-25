module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Kernel

/-! The moments of an averaged reading, lemma 1 of research/phase-diagram/work/deficit-merge.md,
from the comparison (P2) with the envelope, the moments (P3) of nonnegative sums of amplitudes
and the sums (P4) of their covariances over a cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory

variable {N : ℕ+}

/-- The sum of the amplitudes with the weight `w`. -/
def linear (i j : Fin N) (w : Site →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ w.support, w x * amp i j x σ

/-- (P2): a centred reading has at most twice the moment norms of its envelope. -/
def Compare (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (w : Site →₀ ℝ) (F : SpinConfiguration N → ℝ), Envelope i j w F →
    ∫ σ, F σ ∂ν.toMeasure = 0 → ∀ p : ℕ, 2 ≤ p →
      ∫ σ, |F σ| ^ p ∂ν.toMeasure ≤ 2 ^ p * ∫ σ, |linear i j w σ| ^ p ∂ν.toMeasure

/-- (P3): the moment norms of a nonnegative sum of amplitudes grow linearly, in units of its
standard deviation. -/
def Growth (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C : ℝ) : Prop :=
  ∀ w : Site →₀ ℝ, (∀ x, 0 ≤ w x) → ∀ b : ℝ, 0 ≤ b →
    ∑ x ∈ w.support, w x * ∑ y ∈ w.support, w y * link ν.toMeasure (amp i j x) (amp i j y) ≤ b ^ 2 →
      ∀ p : ℕ, 2 ≤ p → ∫ σ, |linear i j w σ| ^ p ∂ν.toMeasure ≤ (C * p * b) ^ p

/-- (P4): the covariances of the amplitudes are nonnegative, and their sum over a cube of the
radius `s` is at most that of the constant `b ^ 2`. -/
structure Spread (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C : ℝ) (s : ℕ)
    (b : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ link ν.toMeasure (amp i j x) (amp i j y)
  sum : ∀ x y, ∑ z ∈ Table.Smooth.box s, link ν.toMeasure (amp i j x) (amp i j (y + z)) ≤
    C * s ^ 3 * b ^ 2

/-- The envelope of an average. -/
def spreadOut (θ w : Site →₀ ℝ) : Site →₀ ℝ :=
  ∑ z ∈ θ.support, |θ z| • w.embDomain (addRightEmbedding z)

theorem spreadOut_sum (θ w : Site →₀ ℝ) (f : Site → ℝ) :
    ∑ y ∈ (spreadOut θ w).support, spreadOut θ w y * f y =
      ∑ z ∈ θ.support, |θ z| * ∑ x ∈ w.support, w x * f (x + z) := by
  have h (v : Site →₀ ℝ) : ∑ y ∈ v.support, v y * f y = Finsupp.linearCombination ℝ f v := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]; rfl
  rw [h, spreadOut, map_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [map_smul, Finsupp.linearCombination_embDomain, ← smul_eq_mul]
  congr 1

variable {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {θ w : Site →₀ ℝ}
  {F : SpinConfiguration N → ℝ}

theorem spreadOut_nonneg (hw : ∀ x, 0 ≤ w x) (y : Site) : 0 ≤ spreadOut θ w y := by
  rw [spreadOut, Finsupp.finsetSum_apply]
  refine sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) ?_
  by_cases hy : y ∈ Set.range (addRightEmbedding z)
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.embDomain_apply_self]; exact hw x
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ hy]

theorem envelope_avg (h : Envelope i j w F) : Envelope i j (spreadOut θ w) (avg move θ F) where
  continuous := continuous_finsetSum _ fun z _ =>
    continuous_const.mul (h.continuous.comp (continuous_move z))
  nonneg := spreadOut_nonneg h.nonneg
  le σ σ' := by
    rw [spreadOut_sum, avg, avg, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.le _ _) (abs_nonneg _)

/-- The variance of the envelope of an average. -/
theorem spreadOut_variance {C b m S a : ℝ} {s : ℕ} (hs : Spread i j ν C s b)
    (hθ : ∀ z ∈ θ.support, ∀ c, |z c| ≤ (s:ℤ)) (hm : ∑ z ∈ θ.support, |θ z| ≤ m)
    (hS : ∀ z, |θ z| ≤ S) (hw : ∀ x, 0 ≤ w x) (ha : ∑ x ∈ w.support, w x ≤ a) (hC : 0 ≤ C) :
    ∑ x ∈ (spreadOut θ w).support, spreadOut θ w x * ∑ y ∈ (spreadOut θ w).support,
      spreadOut θ w y * link ν.toMeasure (amp i j x) (amp i j y) ≤
        (m * a) * (a * (S * (C * s ^ 3 * b ^ 2))) := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have ha0 : 0 ≤ a := (sum_nonneg fun x _ => hw x).trans ha
  have hm0 : 0 ≤ m := (sum_nonneg fun z _ => abs_nonneg _).trans hm
  set T := C * s ^ 3 * b ^ 2
  have hT : 0 ≤ T := by positivity
  have inner (x : Site) : ∑ y ∈ (spreadOut θ w).support,
      spreadOut θ w y * link ν.toMeasure (amp i j x) (amp i j y) ≤ a * (S * T) := by
    rw [spreadOut_sum]
    simp only [mul_sum]
    rw [sum_comm]
    calc _ ≤ ∑ y ∈ w.support, w y * (S * T) := sum_le_sum fun y _ => ?_
      _ = (∑ y ∈ w.support, w y) * (S * T) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
    calc _ = w y * ∑ z ∈ θ.support, |θ z| * link ν.toMeasure (amp i j x) (amp i j (y + z)) := by
          rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ ≤ w y * (S * T) := mul_le_mul_of_nonneg_left ?_ (hw y)
    calc _ ≤ ∑ z ∈ θ.support, S * link ν.toMeasure (amp i j x) (amp i j (y + z)) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hS z) (hs.nonneg _ _)
      _ ≤ ∑ z ∈ Table.Smooth.box s, S * link ν.toMeasure (amp i j x) (amp i j (y + z)) :=
          sum_le_sum_of_subset_of_nonneg (fun z hz => mem_box.2 (hθ z hz))
            fun z _ _ => mul_nonneg hS0 (hs.nonneg _ _)
      _ ≤ S * T := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hs.sum x y) hS0
  have total : ∑ x ∈ (spreadOut θ w).support, spreadOut θ w x ≤ m * a := by
    have h := spreadOut_sum θ w fun _ => 1
    simp only [mul_one] at h
    rw [h, ← sum_mul]
    exact mul_le_mul hm ha (sum_nonneg fun x _ => hw x) hm0
  calc _ ≤ ∑ x ∈ (spreadOut θ w).support, spreadOut θ w x * (a * (S * T)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (inner x) (spreadOut_nonneg hw x)
    _ = (∑ x ∈ (spreadOut θ w).support, spreadOut θ w x) * (a * (S * T)) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right total (by positivity)

/-- Lemma 1: the moments of an averaged reading. -/
theorem average_moment (h2 : Compare i j ν) {C₁ C b a Λ : ℝ} (h3 : Growth i j ν C₁) {K s : ℕ}
    (h4 : Spread i j ν C s b) (hmove : ∀ z, MeasurePreserving (move z) ν.toMeasure ν.toMeasure)
    (hs : 1 ≤ s) (hθ : IsKernel K s θ) (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) (hb : 0 ≤ b) (hΛ : 0 ≤ Λ)
    (hK : 4 * C₁ ^ 2 * (512 * (K:ℝ) ^ 12 * C) ≤ Λ ^ 2) (hF : Lip i j a F)
    (h0 : ∫ σ, F σ ∂ν.toMeasure = 0) : Mom ν.toMeasure (a * Λ * b) (avg move θ F) := by
  obtain ⟨w, hw, ha⟩ := hF
  have ha0 : 0 ≤ a := hw.total_nonneg.trans ha
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  intro p hp
  set c := Real.sqrt (512 * (K:ℝ) ^ 12 * C) * a * b with hc
  have hc0 : 0 ≤ c := by positivity
  have h5 := spreadOut_variance h4 hθ.support hθ.mass hθ.sup hw.nonneg ha hC
  have h6 : 8 * (K:ℝ) ^ 3 * a * (a * (64 * (K:ℝ) ^ 9 / s ^ 3 * (C * s ^ 3 * b ^ 2))) = c ^ 2 := by
    rw [hc, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h7 := h3 _ (spreadOut_nonneg (θ := θ) hw.nonneg) c hc0 (h5.trans h6.le) p hp
  have hm : ∫ σ, avg move θ F σ ∂ν.toMeasure = 0 := by
    rw [mean_avg (lip_tame ⟨w, hw, ha⟩) hmove, h0, mul_zero]
  refine (h2 _ _ (envelope_avg hw) hm p hp).trans
    ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  have h8 : 2 * C₁ * Real.sqrt (512 * (K:ℝ) ^ 12 * C) ≤ Λ := by
    refine le_of_sq_le_sq ?_ hΛ
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  calc 2 * (C₁ * p * c) = p * (a * (2 * C₁ * Real.sqrt (512 * (K:ℝ) ^ 12 * C)) * b) := by
        rw [hc]; ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
