module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Word

/-! Remove exterior paths in a timed reading. Untouched words
increase under deletion. The discarded contribution is bounded
using the second moment on the original ambient graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open MeasureTheory
open NonGaussian.Bridge.Chain (see)
open Scaling.Thermal.Length.Arrival (four_nonneg)
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (D : Finset α) (P : α → I) (a b : I)

/-- The ordinary weight of a word visiting a site that will be
weakened. The clock is neither tested nor restarted in this cost. -/
def spill (q : I → ℝ) (a b : I) (w : List I) : ℝ≥0∞ :=
  if ∀ i ∈ w, q i = 1 then 0 else ordinary G 1 a b w

theorem read_sum {F : (I → ℝ) → ℝ} (hq : 0 ≤ q) (hc : Continuous F)
    (hn : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    (∑' w, Marked.read G q a b (fun r => ENNReal.ofReal (F r)) w) =
      ENNReal.ofReal (see G q a b F) := by
  change Marked.total G q a b _ = _
  rw [Marked.law_total G q a b hc.measurable.ennreal_ofReal, see,
    ofReal_integral_eq_lintegral_ofReal (Chain.integrable_end G hq a b hc)
      ((Marked.law_bound G a b hq).mono fun _ hv => hn _ hv.1 hv.2)]

theorem read_spill {R : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (w : List I) :
    ENNReal.ofReal (4 * R) * Marked.read G 1 a b
      (fun r => ENNReal.ofReal (clock 1 D P r)) w ≤
    ENNReal.ofReal (4 * R) * Marked.read G q a b
      (fun r => ENNReal.ofReal (clock 1 D P r)) w +
      (Marked.read G 1 a b (fun r => ENNReal.ofReal ((clock 1 D P r)^2)) w +
        ENNReal.ofReal (4 * R^2) * spill G q a b w) := by
  by_cases hw : ∀ i ∈ w, q i = 1
  · refine le_trans (mul_le_mul_right (Prediction.read_mono G hq hQ hw
      (continuous_clock 1 D P).measurable.ennreal_ofReal ?_) _) le_self_add
    intro r hr _
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => sub_le_sub_left ?_ _)
    exact mul_le_of_le_one_left (hr _) (hQ _)
  have h := Marked.square G 1 a b (continuous_clock 1 D P).measurable zero_le_one hR w
  rw [spill, ite_eq_right hw]
  simp only [Trial.SquareBound, mul_one, one_pow, ENNReal.ofReal_one, one_mul] at h
  exact h.trans le_add_self

theorem deletion {R τ : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hfull : ∀ i ∈ D, q (P i) = 1) (ht : 0 ≤ τ)
    (hs : (∑' w, spill G q a b w) ≤ ENNReal.ofReal τ) :
    2 * R * diagonal G 1 D P a b ≤ 2 * R * diagonal G q D P a b +
      (second G 1 D P a b + 4 * R^2 * τ) := by
  have h := tsum_le_tsum (read_spill G D P a b hR hq hQ)
  have hc := continuous_clock (1 : I → ℝ) D P
  have hn (r : I → ℝ) (_ : 0 ≤ r) (hr : r ≤ 1) : 0 ≤ clock 1 D P r :=
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hr _)
  have he : clock 1 D P = clock q D P := by
    funext r
    exact Finset.sum_congr rfl fun i hi => by rw [hfull i hi, Pi.one_apply]
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    read_sum G a b zero_le_one hc hn,
    read_sum G a b hq hc (fun r hr hr' => hn r hr (hr'.trans hQ)),
    read_sum G a b (F := fun r => (clock 1 D P r)^2) zero_le_one (hc.pow 2) (fun _ _ _ => sq_nonneg _),
    first_moment G 1 D P a b zero_le_one, he, first_moment G q D P a b hq] at h
  have h₁ := h.trans (add_le_add_right (add_le_add_right (mul_le_mul_right hs _) _) _)
  rw [← he] at h₁
  have hn' : 0 ≤ diagonal G q D P a b := Finset.sum_nonneg fun _ _ => four_nonneg ..
  have h₂ : 0 ≤ second G 1 D P a b := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ _ + (ENNReal.ofReal (second G 1 D P a b) + _) at h₁
  rw [← ENNReal.ofReal_mul (show 0 ≤ 4 * R by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ 4 * R by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ 4 * R^2 by positivity), ← ENNReal.ofReal_add h₂ (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁
  linarith only [h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
