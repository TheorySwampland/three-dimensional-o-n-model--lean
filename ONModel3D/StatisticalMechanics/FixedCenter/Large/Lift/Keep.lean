module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Partial
import Mathlib.MeasureTheory.Integral.Prod

/-! One radius under its own law: two increasing functions are positively
correlated, and a bounded density costs a bounded factor,
uniform-phase-diagram/arm/lift.md, lines 91–99. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MeasureTheory LeeYang PhaseDiagram
open Plane (radius radius_nonneg)

/-- Two functions which increase together are positively correlated. -/
theorem integral_mul_ge {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s t, 0 ≤ (f s - f t) * (g s - g t)) :
    (∫ s, f s ∂μ) * ∫ s, g s ∂μ ≤ ∫ s, f s * g s ∂μ := by
  have hi (p : X → ℝ) (hp : Continuous p) : Integrable p μ :=
    hp.integrable_of_hasCompactSupport (.of_compactSpace _)
  let P := ∫ s, f s * g s ∂μ
  let F := ∫ s, f s ∂μ
  let G := ∫ s, g s ∂μ
  have hL (x y z : ℝ) : ∫ s, (f s * g s - x * f s - y * g s + z) ∂μ = P - x * F - y * G + z := by
    have e1 := integral_add (hi (fun s => f s * g s - x * f s - y * g s)
      (((hf.mul hg).sub (continuous_const.mul hf)).sub (continuous_const.mul hg)))
      (integrable_const z)
    have e2 := integral_sub (hi (fun s => f s * g s - x * f s)
      ((hf.mul hg).sub (continuous_const.mul hf))) (hi (fun s => y * g s) (continuous_const.mul hg))
    have e3 := integral_sub (hi (fun s => f s * g s) (hf.mul hg))
      (hi (fun s => x * f s) (continuous_const.mul hf))
    rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have h1 (t : X) : ∫ s, (f s - f t) * (g s - g t) ∂μ = P - g t * F - f t * G + f t * g t := by
    rw [← hL]
    exact integral_congr_ae (ae_of_all _ fun s => by ring)
  have h2 : 0 ≤ ∫ t, (P - g t * F - f t * G + f t * g t) ∂μ :=
    integral_nonneg fun t => (integral_nonneg fun s => h s t).trans_eq (h1 t)
  have h3 : ∫ t, (P - g t * F - f t * G + f t * g t) ∂μ = P - G * F - F * G + P := by
    rw [← hL]
    exact integral_congr_ae (ae_of_all _ fun s => by ring)
  rw [h3] at h2
  change F * G ≤ P
  linarith only [h2]

/-- A weight with bounded ratio keeps the correlation up to that ratio. -/
theorem integral_weight_ge {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f g w : X → ℝ} {D : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hw : Continuous w) (hf0 : ∀ s, 0 ≤ f s)
    (hg0 : ∀ s, 0 ≤ g s) (hw0 : ∀ s, 0 ≤ w s) (hD : 0 < D) (hwD : ∀ s t, w s ≤ D * w t)
    (h : ∀ s t, 0 ≤ (f s - f t) * (g s - g t)) :
    (∫ s, f s ∂μ) / D * ∫ s, g s * w s ∂μ ≤ ∫ s, f s * (g s * w s) ∂μ := by
  have hi (p : X → ℝ) (hp : Continuous p) : Integrable p μ :=
    hp.integrable_of_hasCompactSupport (.of_compactSpace _)
  let F := ∫ s, f s ∂μ
  let G := ∫ s, g s ∂μ
  let W := ∫ s, g s * w s ∂μ
  let R := ∫ s, f s * (g s * w s) ∂μ
  have hF : 0 ≤ F := integral_nonneg hf0
  have hG : 0 ≤ G := integral_nonneg hg0
  have hR : 0 ≤ R := integral_nonneg fun s => mul_nonneg (hf0 s) (mul_nonneg (hg0 s) (hw0 s))
  have h1 (t : X) : W ≤ D * w t * G := by
    rw [← integral_const_mul]
    refine integral_mono (hi _ (hg.mul hw)) ((hi _ hg).const_mul _) fun s => ?_
    exact (mul_le_mul_of_nonneg_left (hwD s t) (hg0 s)).trans_eq (mul_comm _ _)
  have h2 : W * ∫ s, f s * g s ∂μ ≤ D * G * R := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hi _ (hf.mul hg)).const_mul _)
      ((hi _ (hf.mul (hg.mul hw))).const_mul _) fun s => ?_
    exact (mul_le_mul_of_nonneg_right (h1 s) (mul_nonneg (hf0 s) (hg0 s))).trans_eq (by ring)
  have hW : 0 ≤ W := integral_nonneg fun s => mul_nonneg (hg0 s) (hw0 s)
  have h3 := (mul_le_mul_of_nonneg_left (integral_mul_ge μ hf hg h) hW).trans h2
  change F / D * W ≤ R
  rcases hG.eq_or_lt with h0 | h0
  · obtain ⟨t⟩ : Nonempty X := μ.nonempty_of_neZero
    have h4 := h1 t
    rw [← h0, mul_zero] at h4
    rw [le_antisymm h4 hW, mul_zero]
    exact hR
  · rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    refine le_of_mul_le_mul_right ?_ h0
    change W * (F * G) ≤ D * G * R at h3
    linarith only [h3]

variable {N : ℕ+} {a b : Fin N}

/-- The mean of the ramp is positive for each plane. -/
theorem integral_ramp_pos (hab : a ≠ b) : 0 < ∫ s, ramp (radius a b s) ∂sphereLaw N := by
  have hc : Continuous fun s : Spin N => ramp (radius a b s) :=
    continuous_ramp.comp (Plane.continuous_radius a b)
  let s : Spin N := ⟨EuclideanSpace.single a 1, by simp⟩
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
    (fun s => ramp_nonneg _) (x := s) ?_
  have hr : radius a b s = 1 := by
    have h := Plane.radius_sq hab s
    have h1 : s.val a = 1 := by simp [s]
    have h2 : s.val b = 0 := by simp [s, hab.symm]
    rw [h1, h2] at h
    nlinarith only [h, radius_nonneg (a := a) (b := b) s]
  rw [hr, ramp]
  norm_num

/-- One lower bound serves all planes. -/
theorem exists_ramp (N : ℕ+) : ∃ p : ℝ, 0 < p ∧ ∀ a b : Fin N, a ≠ b →
    p ≤ ∫ s, ramp (radius a b s) ∂sphereLaw N := by
  classical
  let f (t : Fin N × Fin N) : ℝ :=
    if t.1 = t.2 then 1 else ∫ s, ramp (radius t.1 t.2 s) ∂sphereLaw N
  have : Nonempty (Fin N × Fin N) := ⟨⟨0, N.pos⟩, ⟨0, N.pos⟩⟩
  obtain ⟨t, ht⟩ := Finite.exists_min f
  refine ⟨f t, ?_, fun a b hab => (ht (a, b)).trans_eq (ite_eq_right hab)⟩
  by_cases h : t.1 = t.2
  · simp [f, h]
  · simpa [f, h] using integral_ramp_pos h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
