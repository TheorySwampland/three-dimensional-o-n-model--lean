module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Reference

/-!
# Cancellation at the current radius

For each `n` the trial coefficient makes the antipodal reading vanish at that
radius. A doubling step then controls both the new reading and the change of
the trial coefficient. This argument does not assume convergence of the ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ : ℝ} {c : Part}
    {ε C H θ e M L : ℝ} {V X : Observable} {r t n k : ℕ}

theorem Reference.restrict {s t₀ : ℕ} (h : Reference ν Δ c ε H V s t₀)
    (hs : s ≤ r) (ht : t₀ ≤ t) (hrt : r ≤ t) :
    Reference ν Δ c ε H V r t :=
  ⟨h.admissible, dependsOn_box_mono hs h.support, h.radius.trans_le hs, hrt,
    fun n hn => h.positive n (ht.trans hn),
    fun n hn => (h.bound n (ht.trans hn)).restrict hs⟩

/-- The scale-dependent coefficient for a probe relative to the reference. -/
def trialRatio (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (V X : Observable) (n : ℕ) : ℝ :=
  antipodal ν Δ c X n / antipodal ν Δ c V n

/-- The probe with the current leading multiple of the reference subtracted. -/
def residual (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (V X : Observable) (n : ℕ) : Observable :=
  X - trialRatio ν Δ c V X n • V

/-- Data for an iteration starting at scale `t` with the common support `r`. -/
structure Trial (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (ε C H θ e : ℝ) (V X : Observable) (r t : ℕ) : Prop where
  tol : Tolerance ε C H θ e
  step : BoxComparison ν Δ c ε C e r t
  ref : Reference ν Δ c ε H V r t
  probe : Admissible c X
  support : DependsOn X (box r : Set Site)

namespace Trial

local notation "w" => antipodal ν Δ c V
local notation "l" => antipodal ν Δ c X
local notation "b" => trialRatio ν Δ c V X
local notation "D" => residual ν Δ c V X

theorem first_pos (h : Trial ν Δ c ε C H θ e V X r t) : 0 < t :=
  h.ref.radius.trans_le h.ref.start

theorem trial_mul (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n) :
    b n * w n = l n :=
  div_mul_cancel₀ _ (h.ref.positive n hn).ne'

theorem residual_admissible (h : Trial ν Δ c ε C H θ e V X r t) (n : ℕ) :
    Admissible c (D n) :=
  h.probe.sub (h.ref.admissible.smul (b n))

theorem residual_support (h : Trial ν Δ c ε C H θ e V X r t) (n : ℕ) :
    DependsOn (D n) (box r : Set Site) := by
  intro σ τ hs
  simp only [residual, Pi.sub_apply, Pi.smul_apply, h.support hs, h.ref.support hs]

theorem residual_read (h : Trial ν Δ c ε C H θ e V X r t) (n k : ℕ) :
    antipodal ν Δ c (D n) k = l k - b n * w k := by
  have hh := antipodal_linear ν Δ c (IsBoundedObservable.of_admissible h.probe)
    (IsBoundedObservable.of_admissible h.ref.admissible) 1 (-(b n)) k
  simpa only [residual, one_smul, one_mul, neg_smul, neg_mul, sub_eq_add_neg] using hh

theorem residual_zero (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n) :
    antipodal ν Δ c (D n) n = 0 := by
  rw [h.residual_read, h.trial_mul hn, sub_self]

theorem initial (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n)
    (hX : PredictionBound ε r n X M) :
    PredictionBound ε r n (D n) (M + 2 * H * |l n|) := by
  have hu := hX.sub_smul (h.ref.bound n hn) h.probe.1
    (.of_admissible h.ref.admissible) (b n)
  have he : |b n| * (2 * H * w n) = 2 * H * |l n| := by
    rw [mul_left_comm, ← abs_of_pos (h.ref.positive n hn), ← abs_mul, h.trial_mul hn]
  rw [he] at hu
  exact hu

/-- The reference cannot lose a fixed fraction inside a doubling interval. -/
theorem lower (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n)
    (hnk : n ≤ k) (hk : k ≤ 2 * n) : (1 - θ) * w n ≤ w k := by
  have he := (h.step n hn V h.ref.admissible h.ref.support _ (h.ref.bound n hn) k hnk hk).1
  rw [← mul_assoc] at he
  have he' := he.trans (mul_le_mul_of_nonneg_right h.tol.error_double (h.ref.positive n hn).le)
  linarith [(abs_le.mp he').1]

/-- The drift of the trial coefficient is measured using the *new* radius. -/
theorem change (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n)
    (hM : PredictionBound ε r n (D n) M) (hnk : n ≤ k) (hk : k ≤ 2 * n) :
    |b k - b n| * w k ≤ e * M ∧ (k : ℝ) ^ 3 * prediction (D n) k ≤ e * M := by
  obtain ⟨h₁, h₂⟩ := h.step n hn (D n) (h.residual_admissible n) (h.residual_support n)
    M hM k hnk hk
  rw [h.residual_zero hn, sub_zero, h.residual_read] at h₁
  rw [h.residual_zero hn, abs_zero, mul_zero, zero_add] at h₂
  have heq : |b k - b n| * w k = |l k - b n * w k| := by
    rw [← abs_of_pos (h.ref.positive k (hn.trans hnk)), ← abs_mul, sub_mul,
      h.trial_mul (hn.trans hnk), abs_of_pos (h.ref.positive k (hn.trans hnk))]
  exact ⟨heq ▸ h₁, h₂⟩

/-- Transfer a residual bound to another coefficient, using the same cubic reference. -/
theorem retune (h : Trial ν Δ c ε C H θ e V X r t) (hk : t ≤ k)
    (hM : PredictionBound ε r k (D n) M) (u : ℝ) :
    PredictionBound ε r k (X - u • V) (M + 2 * H * (|u - b n| * w k)) := by
  have hu := hM.sub_smul (h.ref.bound k hk) (h.residual_admissible n).1
    (.of_admissible h.ref.admissible) (u - b n)
  have heq : D n - (u - b n) • V = X - u • V := by
    rw [residual, sub_smul]
    abel
  rw [heq, mul_left_comm |u - b n|] at hu
  exact hu

/-- Between the endpoints no contraction is required. -/
theorem between (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n)
    (hM : PredictionBound ε r n (D n) M) (hnk : n ≤ k) (hk : k ≤ 2 * n) :
    PredictionBound ε r k (D k) (2 * M) := by
  have hE : e ≤ 1 := by linarith [h.tol.error_le, h.tol.quarter]
  have hext : PredictionBound ε r k (D n) M := by
    apply hM.extend_preserving h.tol.exponent.le (h.first_pos.trans_le hn) hnk le_rfl
    intro i hni hik
    exact (h.change hn hM hni (hik.trans hk)).2.trans (mul_le_of_le_one_left hM.nonneg hE)
  refine (h.retune (hn.trans hnk) hext (b k)).mono ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.change hn hM hnk hk).1
    (show 0 ≤ 2 * H by linarith [h.tol.height])
  have h₂ := mul_le_mul_of_nonneg_right h.tol.error_double hM.nonneg
  have h₃ := mul_le_mul_of_nonneg_right h.tol.quarter hM.nonneg
  linarith [hM.nonneg]

/-- The envelope contracts by a common factor at the exact doubling endpoint. -/
theorem contract (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n)
    (hM : PredictionBound ε r n (D n) M) :
    PredictionBound ε r (2 * n) (D (2 * n)) ((1 / 2 : ℝ) ^ (ε / 2) * M) := by
  have ha : 0 ≤ (1 / 2 : ℝ) ^ ε := by positivity
  have hext : PredictionBound ε r (2 * n) (D n) (((1 / 2 : ℝ) ^ ε + e) * M) := by
    refine hM.double h.tol.exponent.le (h.first_pos.trans_le hn)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h.tol.error.le) hM.nonneg) ?_
    intro k hnk hk
    exact (h.change hn hM hnk hk).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hM.nonneg)
  have hnn : n ≤ 2 * n := by omega
  refine (h.retune (hn.trans hnn) hext (b (2 * n))).mono ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.change hn hM hnn le_rfl).1
    (show 0 ≤ 2 * H by linarith [h.tol.height])
  have h₂ := mul_le_mul_of_nonneg_right h.tol.small hM.nonneg
  have h₃ := mul_le_mul_of_nonneg_right h.tol.contraction hM.nonneg
  linarith

end Trial
end Calibration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
