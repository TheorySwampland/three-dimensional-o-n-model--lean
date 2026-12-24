module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Slot
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactCurl

/-! Mean products of a current, a second field and a fixed observable. The current
and a second current are controlled by their square norms. A spin field gains the
radius of its support. The means are bilinear forms of the two tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m)

/-- Three factors, with fourth moments for the last two. -/
theorem abs_mean_triple_le (a b w : 𝒜) : |S.mean (a * b * w)| ≤
    Real.sqrt (S.mean (a^2)) *
      Real.sqrt (Real.sqrt (S.mean (b^4)) * Real.sqrt (S.mean (w^4))) := by
  rw [mul_assoc]
  refine (S.abs_mean_mul_le a (b * w)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have h := (le_abs_self _).trans (S.abs_mean_mul_le (b^2) (w^2))
  rwa [← mul_pow, ← pow_mul, ← pow_mul] at h

theorem compact_cur {u : Fin 3 → RealTest} (hu : Compact u) : Compact (cur u) := by
  intro a
  cases a with
  | none =>
    rw [cur_none]
    exact HasCompactSupport.zero
  | some i => exact hu i

theorem compact_spin {f : RealTest} (hf : HasCompactSupport (⇑f)) : Compact (spin f) :=
  (isSlot_single none).compact hf

theorem compact_single (i : Fin 3) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    Compact (Pi.single i f : Fin 3 → RealTest) := by
  intro j
  by_cases h : j = i
  · subst h
    simpa using hf
  · rw [Pi.single_eq_of_ne h]
    exact HasCompactSupport.zero

/-- One current in square mean. -/
theorem exists_current_sq : ∃ C : ℝ, 0 < C ∧ ∀ u : Fin 3 → RealTest, Compact u →
    Real.sqrt (S.mean (S.field (cur u) ^ 2)) ≤ C * Real.sqrt (dot u u) := by
  obtain ⟨C,hC,H⟩ := S.current_bound 1
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,fun u hu => ?_⟩
  rw [← Real.sqrt_mul hC.le]
  simpa only [mul_one, pow_one] using Real.sqrt_le_sqrt (H u hu)

/-- Two currents against a fixed observable. -/
theorem exists_current_pair (w : 𝒜) : ∃ D : ℝ, 0 < D ∧ ∀ u v : Fin 3 → RealTest,
    Compact u → Compact v → |S.mean (S.field (cur u) * S.field (cur v) * w)| ≤
      D * Real.sqrt (dot u u) * Real.sqrt (dot v v) := by
  obtain ⟨A,hA,HA⟩ := S.exists_current_sq
  obtain ⟨C,hC,H⟩ := S.current_bound 2
  let W := Real.sqrt (S.mean (w^4))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  refine ⟨A * Real.sqrt (Real.sqrt C * W) + 1,by positivity,fun u v hu hv => ?_⟩
  have h1 : Real.sqrt (S.mean (S.field (cur v) ^ 4)) ≤ Real.sqrt C * dot v v := by
    refine (Real.sqrt_le_sqrt (H v hv)).trans_eq ?_
    rw [Real.sqrt_mul hC.le, Real.sqrt_sq (dot_self_nonneg v)]
  have h2 : Real.sqrt (Real.sqrt (S.mean (S.field (cur v) ^ 4)) * W) ≤
      Real.sqrt (Real.sqrt C * W) * Real.sqrt (dot v v) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h1 hW)).trans_eq ?_
    rw [← Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) hW), mul_right_comm]
  refine (S.abs_mean_triple_le _ _ w).trans ((mul_le_mul (HA u hu) h2 (Real.sqrt_nonneg _)
    (by positivity)).trans ?_)
  have h3 : 0 ≤ Real.sqrt (dot u u) * Real.sqrt (dot v v) := by positivity
  nlinarith only [h3]

/-- A current and a spin field with small support against a fixed observable. -/
theorem exists_spin_pair (w : 𝒜) : ∃ D : ℝ, 0 < D ∧ ∀ u : Fin 3 → RealTest, Compact u →
    ∀ (x : Point 2) (r L : ℝ), 0 < r → 0 ≤ L → ∀ f : RealTest, (∀ y, ‖f y‖ ≤ L) →
      (∀ y, r < ‖y - x‖ → f y = 0) → |S.mean (S.field (cur u) * S.field (spin f) * w)| ≤
        D * Real.sqrt (dot u u) * Real.sqrt (r^5 * L^2) := by
  obtain ⟨A,hA,HA⟩ := S.exists_current_sq
  obtain ⟨C,hC,H⟩ := S.spin_bound 2
  let W := Real.sqrt (S.mean (w^4))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  refine ⟨A * Real.sqrt (Real.sqrt C * W) + 1,by positivity,fun u hu x r L hr hL f hf hs => ?_⟩
  have h1 : Real.sqrt (S.mean (S.field (spin f) ^ 4)) ≤ Real.sqrt C * (r^5 * L^2) := by
    refine (Real.sqrt_le_sqrt (H x r L hr hL f hf hs)).trans_eq ?_
    rw [Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (Real.sqrt (S.mean (S.field (spin f) ^ 4)) * W) ≤
      Real.sqrt (Real.sqrt C * W) * Real.sqrt (r^5 * L^2) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h1 hW)).trans_eq ?_
    rw [← Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) hW), mul_right_comm]
  refine (S.abs_mean_triple_le _ _ w).trans ((mul_le_mul (HA u hu) h2 (Real.sqrt_nonneg _)
    (by positivity)).trans ?_)
  have h3 : 0 ≤ Real.sqrt (dot u u) * Real.sqrt (r^5 * L^2) := by positivity
  nlinarith only [h3]

/-- The mean of two inserted fields and a fixed observable as a bilinear form. -/
def pairMean (A B : RealTest →ₗ[ℝ] Test) (w : 𝒜) : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ :=
  ((LinearMap.mul ℝ 𝒜).compl₁₂ (S.field ∘ₗ A) (S.field ∘ₗ B)).compr₂
    (S.mean ∘ₗ LinearMap.mulRight ℝ w)

theorem pairMean_apply (A B : RealTest →ₗ[ℝ] Test) (w : 𝒜) (f g : RealTest) :
    S.pairMean A B w f g = S.mean (S.field (A f) * S.field (B g) * w) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
