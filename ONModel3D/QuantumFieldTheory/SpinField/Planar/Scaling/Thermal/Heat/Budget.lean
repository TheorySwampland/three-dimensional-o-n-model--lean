module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Probe

/-! The one-sided heat budget of `heated/budget.md` (1)–(2).
Use the normalized outer profile at radii `(1+x)S`. The second probe
is `x` times the average of the heat mark on a ball of radius proportional
to `x S`. Its value at zero vanishes and its right derivative there is the
point reading. The factor `x²` in the mass bound reflects dimension three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Set Filter UniqueCFT.Stencil

/-- A power bound uniform over all measurements allowed at a given radius. -/
def Bound (F : ℝ → Set ℝ) (a : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ x ∈ F S, |x| ≤ C * S ^ a

theorem Bound.mono {F : ℝ → Set ℝ} {a b : ℝ} (h : Bound F a) (hab : a ≤ b) :
    Bound F b := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with S hs hS x hx
  exact (hs x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hS hab) hC.le)

/-- The two normalized probes for one configuration. The integral `I` is
the total heat response. The outer derivative need only bound it from above.
The polynomial loss `M` in the derivative estimates is independent of order. -/
structure OneSided (n : ℕ) (K M S I : ℝ) (f g : ℝ → ℝ) : Prop where
  outer : Probe n (K * S ^ M) f
  localAverage : Probe n (K * S ^ M) g
  outward : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ 1
  nonneg : 0 ≤ I
  response : I ≤ K * (-reading f)
  zero : g 0 = 0
  mass : ∀ x ∈ Ioc (0 : ℝ) 1, |g x| * x ^ 2 ≤ K * I * S ^ (-(3 : ℝ))

/-- For every fixed order the same geometry constants work for all
admissible marks, including positions which vary with the measured radius. -/
def Budget (Y : ℝ → Set ℝ) (M : ℝ) : Prop :=
  ∀ n : ℕ, ∃ K > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ y ∈ Y S,
    ∃ I f g, OneSided n K M S I f g ∧ y = reading g

namespace OneSided

variable {n : ℕ} {K M S I δ : ℝ} {f g : ℝ → ℝ}

private theorem error (hK : 0 < K) (hS : 1 ≤ S)
    (hn : M + 3 ≤ δ * ↑(n + 1)) :
    errorCost n * (K * S ^ M) * ((S ^ δ)⁻¹) ^ (n + 1) ≤
      errorCost n * K * S ^ (-(3 : ℝ)) := by
  have hp := zero_lt_one.trans_le hS
  rw [← Real.rpow_neg hp.le, ← Real.rpow_mul_natCast hp.le, ← mul_assoc,
    mul_assoc, ← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS
    (by linarith)) (mul_nonneg (errorCost_nonneg n) hK.le)

/-- The one-sided derivative bound costs just one inverse step, even
though the normalizing denominator can decay like `S ^ (-M)`. -/
theorem total (h : OneSided n K M S I f g) (hK : 0 < K) (hS : 1 ≤ S)
    (hδ : 0 < δ) (hn : M + 3 ≤ δ * ↑(n + 1)) (hs : (n : ℝ) + 1 ≤ S ^ δ) :
    I ≤ K * (cost n + errorCost n * K) * S ^ δ := by
  have hp := zero_lt_one.trans_le hS
  have ht := Real.rpow_pos_of_pos hp δ
  have hl := h.outer.estimate (inv_pos.mpr ht) ((mul_inv_le_iff₀ ht).mpr
    (by rwa [one_mul])) (fun x hx _ => h.outward x hx)
  rw [inv_inv, mul_one, mul_comm (S ^ δ)] at hl
  refine h.response.trans (mul_le_mul_of_nonneg_left
    ((neg_le_abs (reading f)).trans hl) hK.le |>.trans ?_)
  rw [mul_assoc K, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((error hK hS hn).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS (by linarith))
      (mul_nonneg (errorCost_nonneg n) hK.le)))) hK.le

/-- A second use of the same stencil converts the integrated budget to
the pointwise exponent. This time the volume costs three inverse steps. -/
theorem point (h : OneSided n K M S I f g) (hK : 0 < K) (hS : 1 ≤ S)
    (hδ : 0 < δ) (hn : M + 3 ≤ δ * ↑(n + 1)) (hs : (n : ℝ) + 1 ≤ S ^ δ) :
    |reading g| ≤ (cost n * (K * (K * (cost n + errorCost n * K))) + errorCost n * K) *
        S ^ (-3 + 4 * δ) := by
  have hp := zero_lt_one.trans_le hS
  have ht := Real.rpow_pos_of_pos hp δ
  have hI := h.total hK hS hδ hn hs
  have h0 := h.nonneg
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x = 0 ∨ (S ^ δ)⁻¹ ≤ x) :
      |g x| ≤ K * I * S ^ (-(3 : ℝ)) * (S ^ δ) ^ 2 := by
    rcases hx' with rfl | hx'
    · rw [h.zero, abs_zero]
      positivity
    have hmul := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_pos.mpr ht).le hx' 2) (abs_nonneg (g x))).trans
        (h.mass x ⟨(inv_pos.mpr ht).trans_le hx', hx.2⟩)
    rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ht _)] at hmul
  have hg := h.localAverage.estimate (inv_pos.mpr ht) ((mul_inv_le_iff₀ ht).mpr
    (by rwa [one_mul])) hb
  rw [inv_inv] at hg
  refine hg.trans ?_
  rw [add_mul]
  refine add_le_add ?_ ((error hK hS hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hS (by linarith)) (mul_nonneg (errorCost_nonneg n) hK.le)))
  have hc := cost_nonneg n
  refine le_trans (b := S ^ δ * (cost n * (K * (K * (cost n + errorCost n * K) * S ^ δ)
    * S ^ (-(3 : ℝ)) * (S ^ δ) ^ 2))) (by gcongr) ?_
  rw [show -3 + 4 * δ = -3 + δ + δ + δ + δ by ring]
  simp only [Real.rpow_add hp]
  exact le_of_eq (by ring)

end OneSided

/-- Point part of (2) of `heated/budget.md` at arbitrary loss. The
derivative order is chosen once, before taking the radius to infinity. -/
theorem Budget.point {Y : ℝ → Set ℝ} {M ε : ℝ} (h : Budget Y M) (hε : 0 < ε) :
    Bound Y (-3 + ε) := by
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 3) / δ)
  have horder : M + 3 ≤ δ * ↑(n + 1) := by
    have hn' := (div_lt_iff₀' hδ).mp hn
    push_cast
    linarith
  obtain ⟨K, hK, hk⟩ := h n
  let C := cost n * (K * (K * (cost n + errorCost n * K))) + errorCost n * K
  have hp : 0 ≤ C := by
    have hc := cost_nonneg n
    have he := errorCost_nonneg n
    unfold C
    positivity
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hk, eventually_ge_atTop 1,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop ((n : ℝ) + 1)] with S hS hs ht y hy
  obtain ⟨I, f, g, H, rfl⟩ := hS y hy
  have hl := H.point hK hs hδ horder ht
  rw [show 4 * δ = ε by unfold δ; ring] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (zero_le_one.trans hs) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
