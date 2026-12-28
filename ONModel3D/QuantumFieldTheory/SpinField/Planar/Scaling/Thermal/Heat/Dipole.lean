module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Smearing the normalized local magnetic response in the very same
dipole covariance used by the infrared argument. The two-point function
is evaluated at the actual outer-leg separation before normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open MeasureTheory Filter Critical.Interaction QFTInfra.Foundation
open Infrared (Cubic Dipole dipoleCov covariance)

/-- Two pairs of insertion points in the original unit windows. -/
abbrev Shape := (Point 2 × Point 2) × (Point 2 × Point 2)

/-- The physical radii have already been moved into the kernel. -/
def weight (H A : Dipole) (γ : Cubic) (z : Shape) : ℝ :=
  ((H.rotate γ).1 z.1.1 * (H.rotate γ).2 z.1.2) * (A.1 z.2.1 * A.2 z.2.2)

def separation (z : Shape) : ℝ := radius (z.2.1 - z.2.2)

theorem integrable_weight (H A : Dipole) (γ : Cubic) : Integrable (weight H A γ) :=
  ((H.rotate γ).1.integrable.mul_prod (H.rotate γ).2.integrable).mul_prod
    (A.1.integrable.mul_prod A.2.integrable)

/-- Only the outer test needs a comparison of its moving denominator. -/
structure Separated (A : Dipole) : Prop where
  first : HasCompactSupport ⇑A.1
  second : HasCompactSupport ⇑A.2
  apart : Disjoint (tsupport ⇑A.1) (tsupport ⇑A.2)

variable {P : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole} {r : ℝ}

/-- One compact range of outer separation ratios works for every cubic
orientation. The assertion also applies to a vanishing test. -/
theorem Separated.range (h : Separated A) (H : Dipole) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ γ z, weight H A γ z ≠ 0 →
      separation z ∈ Set.Icc a b := by
  let K := tsupport ⇑A.1 ×ˢ tsupport ⇑A.2
  have hm (γ : Cubic) (z : Shape) (hz : weight H A γ z ≠ 0) : z.2 ∈ K := by
    have hx := right_ne_zero_of_mul hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩
  by_cases hK : K.Nonempty
  · have hk : IsCompact K := IsCompact.prod h.first h.second
    let d (u : Point 2 × Point 2) := radius (u.1 - u.2)
    have hc : Continuous d := Collision.radius_continuous.comp
      (continuous_fst.sub continuous_snd)
    obtain ⟨x, hx, hlo⟩ := hk.exists_isMinOn hK hc.continuousOn
    obtain ⟨y, hy, hhi⟩ := hk.exists_isMaxOn hK hc.continuousOn
    have hn : x.1 ≠ x.2 := fun he => Set.disjoint_left.mp h.apart hx.1 (he.symm ▸ hx.2)
    have hp : 0 < d x := Collision.radius_pos (sub_ne_zero.mpr hn)
    exact ⟨d x, d y, hp, hp.trans_le (hlo hy), fun γ z hz =>
      ⟨hlo (hm γ z hz), hhi (hm γ z hz)⟩⟩
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun γ z hz => (hK ⟨_, hm γ z hz⟩).elim⟩

/-- Both the comparison and the denominator bound required by the
one-sided heat test follow from relative growth for the same `G`. -/
theorem Separated.comparison (h : Separated A) (hG : Relative G) (H : Dipole) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ S : ℝ, 1 ≤ S → ∀ γ z, weight H A γ z ≠ 0 →
      c * S ^ (-(2 : ℝ)) ≤ G (S * separation z) ∧ G (S * separation z) ≤ K * G S := by
  obtain ⟨a, b, ha, hb, hd⟩ := h.range H
  obtain ⟨c, hc, hl⟩ := hG.denominator hb
  obtain ⟨K, hK, hu⟩ := hG.compare ha
  refine ⟨c, K, hc, hK, fun S hS γ z hz => ?_⟩
  obtain ⟨hx, hy⟩ := hd γ z hz
  exact ⟨hl S _ hS (ha.trans_le hx) hy, hu S _ (zero_lt_one.trans_le hS) hx⟩

/-- The unnormalized separated covariance kernel is integrated against
the four fixed windows. Membership of its normalized values in one fixed
local word class is a statement about the test geometry. -/
structure Smearing (P : FieldLaw 2) (G : ℝ → ℝ) (H A : Dipole) (r : ℝ)
    (L : ℝ → Cubic → Shape → ℝ) (F : ℝ → Set ℝ) : Prop where
  formula : ∀ᶠ S : ℝ in atTop, ∀ γ : Cubic,
    dipoleCov P ((H.rotate γ).scale r) (A.scale S) = ∫ z, weight H A γ z * L S γ z
  admissible : ∀ᶠ S : ℝ in atTop, ∀ γ z, weight H A γ z ≠ 0 →
    L S γ z / G (S * separation z) ∈ F S

variable {L : ℝ → Cubic → Shape → ℝ} {F : ℝ → Set ℝ}

/-- All four integrations and the finite cubic average preserve the
pointwise rate. The constant can depend on the fixed inner radius. -/
theorem Smearing.pairing (h : Smearing P G H A r L F) (hA : Separated A)
    (hG : Relative G) (hr : 0 < r) : Pairing F (covariance P G H A r) := by
  obtain ⟨c, K, hc, hK, hd⟩ := hA.comparison hG H
  let m (γ : Cubic) := ∫ z, |weight H A γ z|
  have hm (γ : Cubic) : 0 ≤ m γ := integral_nonneg fun _ => abs_nonneg _
  have htotal : 0 ≤ ∑ γ, m γ := Finset.sum_nonneg fun γ _ => hm γ
  have hGr := hG.positive r hr
  refine ⟨((∑ γ, m γ) + 1) * K / (48 * G r), by positivity, ?_⟩
  filter_upwards [h.formula, h.admissible, eventually_ge_atTop 1] with S hf ha hS B hB hb
  have hp := zero_lt_one.trans_le hS
  have hGs := hG.positive S hp
  have hγ (γ : Cubic) :
      |dipoleCov P ((H.rotate γ).scale r) (A.scale S)| ≤ m γ * (K * G S * B) := by
    rw [hf γ, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_weight H A γ).abs.mul_const
      (K * G S * B)) ?_).trans_eq (integral_mul_const _ _)
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : weight H A γ z = 0
    · simp [hz]
    obtain ⟨hl, hu⟩ := hd S hS γ z hz
    have hpos := (show 0 < c * S ^ (-(2 : ℝ)) by positivity).trans_le hl
    have htest := hb _ (ha γ z hz)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀' hpos] at htest
    exact mul_le_mul_of_nonneg_left (htest.trans (mul_le_mul_of_nonneg_right hu hB)) (abs_nonneg _)
  rw [covariance, abs_div, abs_of_pos (show 0 < 48 * G r * G S by positivity),
    div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun γ _ => hγ γ).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans_eq ?_
  field_simp

/-- The concrete upper input to the thermal mass contradiction. -/
theorem control_of_smearing {F : ℕ → ℝ → Set ℝ} {i : ℕ} {M : ℝ}
    (hG : Relative G) (hA : Separated A) (hr : 0 < r)
    (hf : Hierarchy F M) (h : Smearing P G H A r L (F i)) :
    Control (covariance P G H A r) :=
  ⟨F, M, i, hf, h.pairing hA hG hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
