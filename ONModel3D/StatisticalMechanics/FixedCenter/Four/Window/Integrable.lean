module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Test

/-! Absolute convergence follows from one integrable envelope per edge.
The test may be unbounded if the envelope times the test is integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)
variable {t : E → ℝ} {L : Arm → ℝ} {H : Sample m → ℝ}

theorem norm_tagged (hs : 0 ≤ s) (ht : ∀ f, |t f| ≤ 1)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1)) (hp : ∀ x, 0 ≤ H x)
    (σ : V → Spin N) (x : Sample m) :
    ‖tagged G e t L H s σ x‖ ≤ bound G.β x * H x := by
  rw [tagged, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_right (norm_packet G e hs (ht e) hL _ _) (hp x)

variable [DecidableEq E]

theorem norm_unrolled (hs : 0 ≤ s) (ht : ∀ f, |t f| ≤ 1)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1)) (hp : ∀ x, 0 ≤ H x)
    (σ : V → Spin N) (f : E) (x : Sample m) :
    ‖unrolled G e t L H s σ f x‖ ≤ major e H G.β f x := by
  unfold unrolled major
  split
  · exact norm_tagged G e hs ht hL hp _ _
  · exact norm_packet G f hs (ht f) unit_scale _ _

theorem integrable_major (hb : Integrable (bound G.β) (law G.β m Δ))
    (hi : Integrable (fun x => bound G.β x * H x) (law G.β m Δ)) (f : E) :
    Integrable (major e H G.β f) (law G.β m Δ) := by
  unfold major
  split_ifs
  · exact hi
  · exact hb

variable [Fintype V] [Fintype E]

omit [DecidableEq E] in
theorem spinWeight_pos (σ : V → Spin N) : 0 < Fill.spinWeight G σ :=
  div_pos (Real.exp_pos _) (LeeYang.partition_pos G.continuous_H)

omit [DecidableEq E] in
theorem continuous_spinWeight : Continuous (Fill.spinWeight G) :=
  G.continuous_H.rexp.div_const _

theorem measurable_table (t : E → ℝ) (L : Arm → ℝ) (s : ℝ) (hH : Measurable H) :
    Measurable (table G e t L H s) := by
  have h := ((Complex.continuous_ofReal.comp (continuous_density G m s)).measurable.mul
    (measurable_test G e t L hH)).comp (pack_preserving G m s).measurable
  rw [show table G e t L H s = _ from funext (table_eq G e t L H s)]
  exact h

theorem integrable_table (hΔ : 0 < Δ) (ht : ∀ f, |t f| ≤ 1)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1)) (hb : Integrable (bound G.β) (law G.β m Δ))
    (hH : Measurable H) (hp : ∀ x, 0 ≤ H x)
    (hi : Integrable (fun x => bound G.β x * H x) (law G.β m Δ)) :
    Integrable (table G e t L H (m * Δ)) (reference G m Δ) := by
  have hσ : Integrable (Fill.spinWeight G) (prior V N) :=
    (continuous_spinWeight G).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hx := Integrable.fintype_prod (μ := fun _ : E => law G.β m Δ) (integrable_major G e hb hi)
  refine (hσ.mul_prod hx).mono' (measurable_table G e t L _ hH).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [table, norm_mul, Complex.norm_real, Real.norm_of_nonneg (spinWeight_pos G _).le, norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun f _ => norm_unrolled G e (by positivity) ht hL hp _ f _)) (spinWeight_pos G _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
