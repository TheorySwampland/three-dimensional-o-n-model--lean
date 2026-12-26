module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Prediction

/-! A direct comparison with the last scale of the telescope. On taking
the auxiliary split parameter equal to the noise amplitude, the only
velocity error is the rescaled heat loss used at the other scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b K h τ σ : ℝ} {d : V → ℝ}
  {ν : Measure (V → ℝ)} [IsProbabilityMeasure ν]
  {g : (V → ℝ) → V → ℝ} {B : (V → ℝ) → Finset V}

theorem noise_loss (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : τ ≤ b) (hK : 0 ≤ K)
    (hσ : 0 < σ) (hσ' : σ ≤ τ^2) {n W : ℝ} (hn : 0 ≤ n) (hw : 0 ≤ W) :
    K / b * (σ * n + σ⁻¹ * W) ≤ K * (τ * n + W / σ^2) := by
  have hb0 := hτ.trans_le hb
  have h1 : σ / b ≤ τ := (div_le_iff₀ hb0).mpr
    (hσ'.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hb hτ.le))
  have h2 : σ ≤ b := hσ'.trans (le_trans (by rw [sq]; exact mul_le_of_le_one_right hτ.le hτ') hb)
  have h3 : W / σ^2 * (σ / b) ≤ W / σ^2 :=
    mul_le_of_le_one_right (by positivity) ((div_le_one hb0).mpr h2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h1 hn) h3) hK)
  apply le_of_eq
  field_simp

theorem last_scale (hn : Network u v J D) (hd : Split.Box d) (t : E → ℝ)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : τ ≤ b) (L : ℝ)
    (hw : ∀ᵐ w ∂ν, w ∈ Set.Icc 0 d) (hK : 0 ≤ K) (hk : Real.exp (-K) ≤ τ)
    (hh : 0 ≤ h) (hB : Measurable B) (hg : Measurable g) (hg' : ∀ w i, |g w i| ≤ 2*h)
    (hσ : 0 < σ) (hσ' : σ ≤ τ^2) :
    |(∫ w, ∑ i, G u v J t b d (B w) w i * g w i ∂ν) -
        Replica.pairing ν (fun w => G u v J t b d (B w) w) g σ| ≤
      K * (τ * Fintype.card V + Heat.predictionLoss ν id g σ / σ^2) +
        4 * h / b * ((∫ w, price u v J (fun e => 2*t e) d L w ∂ν) +
          L * (∫ w, ((B w).card : ℝ) ∂ν) +
          Real.exp (Angular.price D 3) * (τ * Fintype.card V)) := by
  have hb0 := hτ.trans_le hb
  refine (fine hn hd t hb0 L hw hK hσ hh hB hg hg' hσ).trans (add_le_add
    (noise_loss hτ hτ' hb hK hσ hσ' (Nat.cast_nonneg _) (Heat.predictionLoss_nonneg _ _ _ _))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)))
  rw [mul_assoc, mul_comm _ (Real.exp (-K))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
    (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
