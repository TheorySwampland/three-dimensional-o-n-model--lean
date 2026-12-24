module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.PressureBound

/-! The square root of the magnetization in a positive field is Lipschitz in
the inverse temperature, uniform-phase-diagram/arm/thermal.md, (2) and lines 59–67,
and the magnetization on dyadic tori bounds the spontaneous one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory Filter LeeYang PhaseDiagram Response
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total fieldFactor_le
  fieldFactor_pos)

variable {N : ℕ+} {e a : Fin N} {h : ℝ}

section Quotient

variable {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T)

theorem level_temperature_deriv (β : ℝ) : HasDerivAt (fun t => level t p e h)
    (covariance (tilt β p e h) (torusEnergy p) (total e) / Fintype.card T) β := by
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht (t : ℝ) : tilt t p e h = fun σ => h * total e σ + t * torusEnergy p σ := by
    funext σ
    rw [tilt, action, add_comm]
  have h1 : (fun t => level t p e h) = fun t =>
      mean (fun σ => h * total e σ + t * torusEnergy p σ) (total e) / Fintype.card T := by
    funext t
    rw [← ht, mean_total]
    field_simp
  rw [h1, ht, covariance_comm]
  exact (mean_deriv ((continuous_total e T).const_mul h) (continuous_total e T)
    (continuous_torusEnergy N p) β).div_const _

/-- The change of the magnetization with the temperature. -/
theorem sqrt_level_le (ha : a ≠ e) (hh : 0 < h) {C r₀ r₁ : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r₀)
    (hv : ∀ t ∈ Set.Icc r₀ r₁, covariance (tilt t p e h) (torusEnergy p) (torusEnergy p) ≤
      C * h^(-(2/3):ℝ) * Fintype.card T) {β β' : ℝ} (hβ : β ∈ Set.Icc r₀ r₁)
    (hβ' : β' ∈ Set.Icc r₀ r₁) :
    Real.sqrt (level β' p e h) ≤ Real.sqrt (level β p e h) +
      Real.sqrt C / 2 * h^(-(5/6):ℝ) * |β' - β| := by
  let V : ℝ := Fintype.card T
  have hV : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  let L := Real.sqrt C / 2 * h^(-(5/6):ℝ)
  have hl (t : ℝ) (ht : t ∈ Set.Icc r₀ r₁) : 0 ≤ level t p e h :=
    level_nonneg p (hr.trans ht.1) ha hh
  have h1 (ε : ℝ) (hε : 0 < ε) : Real.sqrt (level β' p e h + ε) ≤
      Real.sqrt (level β p e h + ε) + L * |β' - β| := by
    have hd (t : ℝ) (ht : t ∈ Set.Icc r₀ r₁) :
        HasDerivAt (fun s => Real.sqrt (level s p e h + ε))
          (covariance (tilt t p e h) (torusEnergy p) (total e) / V /
            (2 * Real.sqrt (level t p e h + ε))) t :=
      ((level_temperature_deriv p t).add_const ε).sqrt (by linarith [hl t ht])
    have hb (t : ℝ) (ht : t ∈ Set.Icc r₀ r₁) :
        ‖covariance (tilt t p e h) (torusEnergy p) (total e) / V /
          (2 * Real.sqrt (level t p e h + ε))‖ ≤ L := by
      have hs : 0 < Real.sqrt (level t p e h + ε) :=
        Real.sqrt_pos.mpr (by linarith [hl t ht])
      have h2 := abs_mixed_le p (hr.trans ht.1) ha hh hC (le_add_of_nonneg_right hε.le) (hv t ht)
      rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hV, abs_of_pos (by positivity : 0 <
        2 * Real.sqrt (level t p e h + ε)), div_div, div_le_iff₀ (by positivity)]
      refine h2.trans_eq ?_
      rw [Real.sqrt_mul hC]
      simp only [L]
      ring
    have := (convex_Icc r₀ r₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hb hβ hβ'
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    linarith [(abs_le.mp this).2]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h2 := h1 (δ^2) (by positivity)
  have h3 : Real.sqrt (level β' p e h) ≤ Real.sqrt (level β' p e h + δ^2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have h4 : Real.sqrt (level β p e h + δ^2) ≤ Real.sqrt (level β p e h) + δ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (hl β hβ), Real.sqrt_nonneg (level β p e h), hδ]
  change _ ≤ _ + L * |β' - β| + δ
  linarith

end Quotient

/-- The spontaneous magnetization is at most the one in a positive field, up
to a surface term. -/
theorem spontaneous_le_level (β : ℝ) (e : Fin N) {k : ℕ} (hk : 0 < k) (hh : 0 < h) (h1 : h ≤ 1) :
    spontaneousMagnetization N β ≤ level β (dyadicProjection k) e h +
      (1488 * |β| + 18) / (h * 2^(k+2)) := by
  obtain ⟨μ, hμ, -⟩ := Face.exists_maximal β e
  have h2 := hμ.le_log_fieldFactor_dyadic hk hh h1
  have h3 := Real.log_le_log (fieldFactor_pos β (dyadicProjection k) e h)
    (fieldFactor_le β (dyadicProjection k) e h)
  rw [Real.log_exp] at h3
  have hc : (Fintype.card (DyadicTorus k) : ℝ) = (2^(k+2))^3 := by simp [DyadicTorus]
  rw [hc] at h3
  change _ ≤ h * ((2^(k+2))^3 * level β (dyadicProjection k) e h) at h3
  push_cast at h2
  have hs : (0:ℝ) < 2^(k+2) := by positivity
  let s : ℝ := 2^(k+2)
  refine le_of_mul_le_mul_left ?_ (show 0 < h * s^3 by positivity)
  calc
    _ ≤ h * (s^3 * level β (dyadicProjection k) e h) + (1488 * |β| + 18) * s^2 := by linarith
    _ = _ := by
      simp only [s]
      field_simp

theorem eventually_spontaneous_le (β : ℝ) (e : Fin N) (hh : 0 < h) (h1 : h ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ k in atTop,
      spontaneousMagnetization N β ≤ level β (dyadicProjection k) e h + δ := by
  have ht : Tendsto (fun k : ℕ => (1488 * |β| + 18) / (h * (2:ℝ)^(k+2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 2)).const_mul_atTop hh)
  filter_upwards [ht.eventually_lt_const hδ, eventually_gt_atTop 0] with k hk hk0
  exact (spontaneous_le_level β e hk0 hh h1).trans (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
