module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Diagonal

/-! The cost of the quadratic coefficient in the two-copy argument.
The small scale at which one must use the coarse estimate is chosen
before the radius tends to infinity, uniformly in the two signed windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Diagonal

open Filter MeasureTheory QFTInfra.Foundation

variable {J : Type} [Fintype J] {K : J → Set (Point 2 × Point 2)}
  {Δ M D S q w R : ℝ}

/-- Outside the very near pairs one magnetic layer pays the inductive
bound `|w|` plus the error in replacing a heat mark. At a near pair both layers may use the crude bound. The
common prefactor `R` includes the cost of the small-window rescaling. -/
def Far (K : J → Set (Point 2 × Point 2)) (Δ D S w R : ℝ)
    (f : Positions J → ℝ) : Prop :=
  ∀ᵐ z ∂domain K,
    (∀ i, S ^ (-D) < gap z i) → |f z| ≤ R * (|w| + S ^ (-(11 : ℝ))) * cost (4*Δ) z

/-- The normalized integrand of the double magnetic test on the small
diagonal set. -/
def Near (K : J → Set (Point 2 × Point 2)) (Δ M D S R : ℝ)
    (f : Positions J → ℝ) : Prop :=
  ∀ᵐ z ∂domain K, (∃ i, gap z i ≤ S ^ (-D)) → |f z| ≤ R * S ^ M * cost (4*Δ) z

private theorem absorb (hS : 1 ≤ S) (hd : M + 11 ≤ D * (q - 4*Δ)) :
    S ^ M * (S ^ (-D)) ^ (q - 4*Δ) ≤ S ^ (-(11 : ℝ)) := by
  have hp := zero_lt_one.trans_le hS
  rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hS (by linarith)

theorem integral_bound (hk : ∀ i, IsCompact (K i)) (hΔ : 0 < Δ)
    (hq : 4*Δ < q) (h₃ : q < 3) (hd : M + 11 ≤ D * (q - 4*Δ))
    (hS : 1 ≤ S) (hR : 0 ≤ R) {f : Positions J → ℝ}
    (hf : Far K Δ D S w R f) (hn : Near K Δ M D S R f) :
    |∫ z, f z ∂domain K| ≤ R * (∫ z, envelope q z ∂domain K) *
      (|w| + S ^ (-(11 : ℝ))) := by
  have hp := zero_lt_one.trans_le hS
  have h₄ : 0 < 4*Δ := by positivity
  have hi := integrable hk (h₄.trans hq) h₃
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi.const_mul R).mul_const
    (|w| + S ^ (-(11 : ℝ)))) ?_).trans_eq ?_
  · filter_upwards [hf, hn] with z hz hb
    rw [Real.norm_eq_abs]
    have he := envelope_nonneg q z
    by_cases hc : ∃ i, gap z i ≤ S ^ (-D)
    · refine (hb hc).trans ?_
      calc
        _ ≤ R * S ^ M * ((S ^ (-D)) ^ (q - 4*Δ) * envelope q z) :=
          mul_le_mul_of_nonneg_left (near h₄ hq hc) (by positivity)
        _ = R * envelope q z * (S ^ M * (S ^ (-D)) ^ (q - 4*Δ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((absorb hS hd).trans (le_add_of_nonneg_left (abs_nonneg w))) (by positivity)
    · push Not at hc
      refine (hz hc).trans ?_
      calc
        _ ≤ R * (|w| + S ^ (-(11 : ℝ))) * envelope q z :=
          mul_le_mul_of_nonneg_left (le_envelope h₄ hq z) (by positivity)
        _ = _ := by ring
  · rw [integral_mul_const, integral_const_mul]

/-- The `Q` cost needed for `Heat.Quadratic`. No control of the improved
bound is required below the chosen separation power. -/
theorem eventual_cost (hk : ∀ i, IsCompact (K i)) (hΔ : 0 < Δ) (h₃ : Δ < 3/4)
    (M : ℝ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ D > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ (w : ℝ) (f : Positions J → ℝ),
      Far K Δ D S w (C * S ^ (δ/2)) f → Near K Δ M D S (C * S ^ (δ/2)) f →
      (∫ z, f z ∂domain K) ≤ S ^ δ * (|w| + S ^ (-(11 : ℝ))) := by
  obtain ⟨q, D, hq, hq', hD, hd⟩ := select (M := M) h₃
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop
    (C * ∫ z, envelope q z ∂domain K)] with S hS ht w f hf hn
  have hp := zero_lt_one.trans_le hS
  refine (le_abs_self _).trans ((integral_bound hk hΔ hq hq' hd hS
    (by positivity) hf hn).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ S ^ (δ/2))).trans_eq
    (by rw [← Real.rpow_add hp, add_halves])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Diagonal
