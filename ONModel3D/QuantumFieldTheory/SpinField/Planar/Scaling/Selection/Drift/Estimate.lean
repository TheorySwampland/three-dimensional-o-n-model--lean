module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A drift estimate along visits to a chart. The cost at the beginning
of the step controls both endpoints, including the first exit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- One fixed coordinate sequence and its true displacements. Only the
initial index of each step is required to lie in the visiting filter. -/
structure Drift (l : Filter ℕ) (x : ℕ → E) (w ε : ℕ → ℝ) (f : E → E) (c b : ℝ) : Prop where
  near : Tendsto x l (𝓝 0)
  cost : Tendsto w l (𝓝 0)
  nonneg : ∀ᶠ i in l, 0 ≤ w i
  upper : ∀ᶠ i in l, ‖x (i+1) - x i‖ ≤ b * w i
  lower : ∀ᶠ i in l, 2 * ε i ≤ w i → c * w i ≤ ‖x (i+1) - x i‖
  error : ∀ η > (0 : ℝ), ∃ B : ℝ, ∀ᶠ i in l,
    ‖x (i+1) - x i - f (x i)‖ ≤ η * ‖f (x i)‖ + B * w i ^ 2

variable {l : Filter ℕ} {x : ℕ → E} {w ε : ℕ → ℝ} {f : E → E} {c b : ℝ}

namespace Drift

variable (h : Drift l x w ε f c b)

include h

theorem tendsto_next : Tendsto (fun i => x (i+1)) l (𝓝 0) := by
  have hw := h.cost.const_mul b
  rw [mul_zero] at hw
  apply h.near.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hw
  filter_upwards [h.upper] with i hi
  rwa [dist_comm, dist_eq_norm]

private theorem error_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ‖x (i+1) - x i - f (x i)‖ ≤ η * (‖f (x i)‖ + w i) := by
  obtain ⟨B, hB⟩ := h.error η hη
  have hw := h.cost.const_mul B
  rw [mul_zero] at hw
  filter_upwards [hB, h.nonneg, hw.eventually_le_const hη] with i hi hw' hi'
  rw [mul_add]
  apply hi.trans
  rw [sq, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hi' hw')

theorem force_upper : ∀ᶠ i in l, ‖f (x i)‖ ≤ (2 * b + 1) * w i := by
  filter_upwards [h.error_le (half_pos zero_lt_one), h.upper] with i he hv
  rw [norm_sub_rev] at he
  linarith only [he, hv, norm_sub_norm_le (f (x i)) (x (i+1) - x i)]

/-- The error is small relative to the cost even on steps dominated by the background. -/
theorem relative_error (hb : 0 ≤ b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ‖x (i+1) - x i - f (x i)‖ ≤ η * w i := by
  have hpos : 0 < 2 * b + 2 := by positivity
  filter_upwards [h.error_le (div_pos hη hpos), h.force_upper] with i he hu
  refine he.trans ((mul_le_mul_of_nonneg_left
    (show ‖f (x i)‖ + w i ≤ (2 * b + 2) * w i by linarith only [hu])
    (div_pos hη hpos).le).trans_eq ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']

theorem force_lower (hc : 0 < c) (hb : 0 ≤ b) :
    ∀ᶠ i in l, 2 * ε i ≤ w i → c / 2 * w i ≤ ‖f (x i)‖ := by
  filter_upwards [h.relative_error hb (half_pos hc), h.lower] with i he hv
  intro hi
  linarith only [hv hi, he, norm_sub_norm_le (x (i+1) - x i) (f (x i))]

variable [NormedSpace ℝ E]

theorem force_endpoints (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0) :
    ∀ᶠ i in l, ‖f (x i)‖ ≤ (3 * b + 1) * w i ∧
      ‖f (x (i+1))‖ ≤ (3 * b + 1) * w i := by
  have hs : ∀ᶠ z : E × E in 𝓝 (0, 0), ‖f z.1 - f z.2‖ ≤ ‖z.1 - z.2‖ := by
    simpa only [zero_apply, sub_zero, one_mul] using hf.isLittleO.bound zero_lt_one
  filter_upwards [h.upper, h.force_upper, (h.tendsto_next.prodMk_nhds h.near).eventually hs]
    with i hv hu hd
  change ‖f (x (i+1)) - f (x i)‖ ≤ ‖x (i+1) - x i‖ at hd
  constructor
  · linarith only [hu, (norm_nonneg _).trans hv]
  · linarith only [hu, hd.trans hv, norm_sub_norm_le (f (x (i+1))) (f (x i))]

end Drift

variable [NormedSpace ℝ E] {U : E → ℝ} {a L D δ : ℝ}

private theorem price_le {t u v M : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hv : 0 ≤ v) (hu : 0 ≤ u) (h : |t| ≤ D * u ^ (1 + δ)) (he : u ≤ M * v) :
    |t| ≤ (D + 1) * M ^ (1 + δ) * v ^ (1 + δ) := by
  rw [mul_assoc, ← Real.mul_rpow hM hv]
  exact h.trans (mul_le_mul (lt_add_one _).le (Real.rpow_le_rpow hu he (by positivity))
    (Real.rpow_nonneg hu _) (by positivity))

/-- The potential is fixed before the visiting filter and the step sequence.
The gain constant and the endpoint constant are uniform over those choices. -/
theorem gain_of_potential (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0)
    (ha : 0 < a) (hL : 0 < L) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hz : ∀ᶠ y in 𝓝 (0 : E), |U y| ≤ D * ‖f y‖ ^ (1 + δ))
    (hg : ∀ᶠ z : E × E in 𝓝 (0, 0),
      a * ‖f z.1‖ ^ 2 - L * ‖z.2 - z.1 - f z.1‖ ^ 2 ≤ U z.2 - U z.1)
    (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ d > (0 : ℝ), ∃ A > (0 : ℝ), ∀ {l x w ε}, Drift l x w ε f c b →
      ∀ᶠ i in l, Gain w ε (U ∘ x) d A δ i := by
  let d := a / 2 * (c / 2) ^ 2
  have hd : 0 < d := by unfold d; positivity
  let η := min 1 (d / L)
  have hη : 0 < η := lt_min zero_lt_one (div_pos hd hL)
  have hη' : L * η ^ 2 ≤ d := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hη.le
      (show η ≤ 1 from min_le_left _ _)) hL.le).trans
        ((le_div_iff₀' hL).mp (min_le_right _ _))
  have hM : 0 < 3 * b + 1 := by positivity
  refine ⟨d, hd, (D + 1) * (3 * b + 1) ^ (1 + δ), by positivity, ?_⟩
  intro l x w ε h
  filter_upwards [h.nonneg, h.force_endpoints hf, h.near.eventually hz,
    h.tendsto_next.eventually hz, (h.near.prodMk_nhds h.tendsto_next).eventually hg,
    h.force_lower hc hb, h.relative_error hb hη] with i hw hu hx hy hi hl he
  refine ⟨?_, price_le hD hδ hM.le hw (norm_nonneg _) hx hu.1,
    price_le hD hδ hM.le hw (norm_nonneg _) hy hu.2⟩
  intro hlarge
  apply le_trans _ hi
  have hmain := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (half_pos hc).le hw) (hl hlarge) 2) ha.le
  have herr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hL.le
  rw [mul_pow, ← mul_assoc] at herr hmain
  have hsmall := herr.trans (mul_le_mul_of_nonneg_right hη' (sq_nonneg _))
  change d * w i ^ 2 ≤ a * ‖f (x i)‖ ^ 2 - L * ‖x (i+1) - x i - f (x i)‖ ^ 2
  unfold d at hsmall ⊢
  linarith only [hmain, hsmall]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
