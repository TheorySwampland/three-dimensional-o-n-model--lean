module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Refine.Limit

/-! Positivity at finite mesh passes through the common test.
It fixes the sign of the lower endpoint term after averaging. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}
    {T : ℝ} {n : ℕ} {t : ℕ → ℝ} {J : ℝ → ℝ} {K : ℕ → ℕ → ℝ → ℝ}

theorem charge_nonnegative (h : Transfer S ρ T n t J K) (hs : Submodular S)
    (hm : 0 < Ratio.mass T n) :
    ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → k+2 ≤ 12*m →
      0 ≤ ∫ κ, K m k κ ∂ρ.toMeasure := by
  filter_upwards [h.limit] with m hl k hk hu
  apply nonneg_of_mul_nonneg_right _ hm
  apply ge_of_tendsto (hl k hk hu)
  exact Eventually.of_forall fun i => integral_nonneg fun z =>
    mul_nonneg (Potential.cutoff_range T n z.1).1 (twin_nonneg hs ..)

theorem dyadic_anti (h : Transfer S ρ T n t J K)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2)
    (hs : Submodular S) (hm : 0 < Ratio.mass T n) :
    ∀ᶠ j : ℕ in atTop, (∫ κ, field J K (2^(j+1)) κ ∂ρ.toMeasure) ≤
      ∫ κ, field J K (2^j) κ ∂ρ.toMeasure := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hd : Tendsto (fun j : ℕ => 2*2^j) atTop atTop :=
    tendsto_atTop_mono (fun j => by omega) hp
  filter_upwards [hp.eventually (refine_average h hρ hm),hp.eventually h.charge,
    hd.eventually h.charge,hd.eventually (charge_nonnegative h hs hm)] with j hr hi hi' hu
  simp only [pow_succ',field]
  rw [integral_reading h.pole hi',integral_reading h.pole hi]
  apply sub_nonneg.mp
  rw [refine_reading (K := fun k => ∫ κ, K (2^j) k κ ∂ρ.toMeasure)
    (K' := fun k => ∫ κ, K (2*2^j) k κ ∂ρ.toMeasure) _ (by positivity) hr]
  have hj : 0 < (2:ℕ)^j := by positivity
  have h₁ := hu 1 (by decide) (by omega)
  have h₂ := hu 2 (by decide) (by omega)
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg zero_le_two h₁) h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
