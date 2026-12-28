module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Weight

/-! # Geometric accumulation of the width errors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Filter

/-- Sum the errors in successive doublings by using their geometric
primitive. The stopping fraction can vary in a twofold interval. -/
theorem doublings {t τ D B δ : ℝ} (Z : ℝ → ℝ)
    (ht : 0 < t) (ht' : t ≤ τ) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hstep : ∀ u : ℝ, t ≤ u → 2*u ≤ τ → Z u ≤ Z (2*u) + D * u^δ)
    (hend : ∀ u : ℝ, t ≤ u → τ/2 ≤ u → u ≤ τ → Z u ≤ B) :
    Z t ≤ B + D / (2^δ-1) * τ^δ := by
  let R := D / (2^δ-1)
  have h₂ := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hδ)
  have hR : 0 ≤ R := div_nonneg hD h₂.le
  have stop (u : ℝ) (hu : t ≤ u) (hv : u ≤ τ) (he : τ/2 ≤ u) :
      Z u + R * u^δ ≤ B + R * τ^δ :=
    add_le_add (hend u hu he hv) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ht.le.trans hu) hv hδ.le) hR)
  have enough (k : ℕ) (u : ℝ) (hu : t ≤ u) (hv : u ≤ τ) (hk : τ/2 ≤ 2^k * u) :
      Z u + R * u^δ ≤ B + R * τ^δ := by
    induction k generalizing u with
    | zero => exact stop u hu hv (by simpa using hk)
    | succ k ih =>
      by_cases he : τ/2 ≤ u
      · exact stop u hu hv he
      have hu' := ht.trans_le hu
      have hv' : 2*u ≤ τ := by linarith only [he]
      have hh := ih (2*u) (by linarith only [hu,ht]) hv'
        (by rwa [pow_succ,mul_assoc] at hk)
      have hc : D * u^δ + R * u^δ = R * (2*u)^δ := by
        rw [Real.mul_rpow (by norm_num) hu'.le]
        unfold R
        field_simp
        ring
      refine (add_le_add_left (hstep u hu hv') _).trans ?_
      rwa [add_assoc,hc]
  obtain ⟨k,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (τ / 2 / t) |>.exists
  exact (le_add_of_nonneg_right (mul_nonneg hR (Real.rpow_nonneg ht.le _))).trans
    (enough k t le_rfl ht' ((div_le_iff₀ ht).mp hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
