module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic

/-! The actual uniform spin window and its two-sign channel. A mixture
of the trials depends only on the two means of their clipped vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory Finset

def reading (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) : SpinSpace 2 :=
  (a / F.card) • ∑ x ∈ F, (σ x).val

def trial (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) (y : Bit) : ℝ :=
  law (clipped (reading F a σ)) y

theorem continuous_reading (F : Finset Site) (a : ℝ) : Continuous (reading F a) := by
  have hs : Continuous fun σ : SpinConfiguration 2 => ∑ x ∈ F, (σ x).val :=
    continuous_finsetSum F fun x _ => continuous_subtypeVal.comp (continuous_apply x)
  exact hs.const_smul (a / F.card)

theorem reading_apply (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) (i : Fin 2) :
    reading F a σ i = a / F.card * ∑ x ∈ F, (σ x).val i := by
  change EuclideanSpace.proj i (reading F a σ) = _
  erw [reading, map_smul, map_sum, smul_eq_mul]
  rfl

theorem reading_congr {F : Finset Site} {σ τ : SpinConfiguration 2}
    (h : ∀ x ∈ F, σ x = τ x) (a : ℝ) : reading F a σ = reading F a τ := by
  unfold reading
  congr 1
  exact sum_congr rfl fun x hx => congrArg Subtype.val (h x hx)

theorem norm_reading (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) :
    ‖reading F a σ‖ ≤ |a| := by
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h, reading]
  rw [reading, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have hF : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [norm_eq_of_mem_sphere, sum_const, nsmul_eq_mul, mul_one]
  exact (div_mul_cancel₀ _ hF).le

theorem continuous_trial (F : Finset Site) (a : ℝ) (y : Bit) :
    Continuous fun σ => trial F a σ y :=
  continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_clipped i).comp (continuous_reading F a)))

theorem trial_bound (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) (y : Bit) :
    1 / 2 ≤ trial F a σ y ∧ trial F a σ y ≤ 3 / 2 :=
  law_bound (abs_clipped _) _

theorem trial_mass (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) :
    (∑ y, trial F a σ y) / 4 = 1 := law_mass _

theorem trial_mean (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) (i : Fin 2) :
    (∑ y, answer y i * trial F a σ y) / 4 = clipped (reading F a σ) i := law_mean _ _

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k : Ω → ℝ} {v : Ω → Fin 2 → ℝ}

/-- The formula also applies to a posterior with a history-dependent density. -/
theorem integral_law (hk : (∫ x, k x ∂μ) = 1)
    (hv : ∀ i, Integrable (fun x => v x i * k x) μ) (y : Bit) :
    (∫ x, law (v x) y * k x ∂μ) = law (fun i => ∫ x, v x i * k x ∂μ) y := by
  have hint (i : Fin 2) := (hv i).const_mul (answer y i)
  simp only [law, add_mul, one_mul, sum_mul, mul_assoc]
  rw [integral_add (integrable_of_integral_eq_one hk)
      (integrable_finsetSum _ fun i _ => hint i), hk,
    integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [integral_const_mul]

theorem integral_trial (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : Finset Site)
    (a : ℝ) (y : Bit) :
    (∫ σ, trial F a σ y ∂ν.toMeasure) =
      law (fun i => ∫ σ, clipped (reading F a σ) i ∂ν.toMeasure) y := by
  have hi (i : Fin 2) : Integrable (fun σ => clipped (reading F a σ) i) ν.toMeasure :=
    ((continuous_clipped i).comp (continuous_reading F a)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simpa only [mul_one, trial] using
    integral_law (μ := ν.toMeasure) (k := fun _ => 1) (v := fun σ => clipped (reading F a σ))
      (by simp) (fun i => by simpa only [mul_one] using hi i) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
