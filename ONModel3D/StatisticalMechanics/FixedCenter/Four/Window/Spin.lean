module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Remaining

/-! Combine the selected edge with the remaining original-bond weights.
The full shifted partition estimate is used only for the spin integral
at fixed local data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)
variable {t : E → ℝ} {L : Arm → ℝ} {H : Sample m → ℝ}
variable [Fintype V] [Fintype E] [DecidableEq E]

def observable (t : E → ℝ) (L : Arm → ℝ) (s : ℝ) (x : Sample m) (σ : V → Spin N) :=
  insertions G e s (t e) L x σ *
    (strip G e (t e) σ * (Tilted.bias G t σ * (Real.exp (G.H σ) : ℂ)))

theorem remaining_eq (t : E → ℝ) (L : Arm → ℝ) (H : Sample m → ℝ) (s : ℝ)
    (σ : V → Spin N) (x : Sample m) :
    remaining G e t L H s (σ,x) =
      observable G e t L s x σ * ((H x / LeeYang.partition G.H : ℝ) : ℂ) := by
  simp only [remaining, coefficient, tagged, packet_bias, observable, Fill.spinWeight,
    ← original_prod G t, Complex.ofReal_div]
  rw [← prod_erase_mul univ (fun f => original G f (t f) σ) (mem_univ e)]
  ring

theorem norm_remaining (hs : 0 ≤ s) (ht : ∀ f, |t f| ≤ 1)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (hins : Trace.Inserts (G.u e) (G.v e)
      (fun σ => Tilted.bias G t σ * (Real.exp (G.H σ) : ℂ)) (LeeYang.partition G.H * B))
    (hp : ∀ x, 0 ≤ H x) (x : Sample m) :
    ‖∫ σ, remaining G e t L H s (σ,x) ∂prior V N‖ ≤ B * (bound G.β x * H x) := by
  have hw := (continuous_bias G t).mul (Complex.continuous_ofReal.comp G.continuous_H.rexp)
  have h := pointwise G e hs (ht e) hL hw hins x
  have hZ := LeeYang.partition_pos G.continuous_H
  simp only [remaining_eq]
  rw [integral_mul_const, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (hp x) hZ.le)]
  refine (mul_le_mul_of_nonneg_right h (div_nonneg (hp x) hZ.le)).trans_eq ?_
  field_simp

theorem average (hs : 0 ≤ s) (ht : ∀ f, |t f| ≤ 1)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (hins : Trace.Inserts (G.u e) (G.v e)
      (fun σ => Tilted.bias G t σ * (Real.exp (G.H σ) : ℂ)) (LeeYang.partition G.H * B))
    (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hi : Integrable (fun x => bound G.β x * H x) (law G.β m Δ)) :
    ‖∫ σ, ∫ x, remaining G e t L H s (σ,x) ∂law G.β m Δ ∂prior V N‖ ≤
      B * ∫ x, bound G.β x * H x ∂law G.β m Δ := by
  have h := integrable_remaining G e hs ht hL hH hp hi
  rw [integral_integral_swap (f := fun σ x => remaining G e t L H s (σ,x)) h, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul B)
    (ae_of_all _ fun x => norm_remaining G e hs ht hL hins hp x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
