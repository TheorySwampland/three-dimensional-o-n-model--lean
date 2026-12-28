module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical time before the first arrival at the field vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open MeasureTheory
open NonGaussian.Bridge (response response_nonneg continuous_response)
open Twist.Row
open Scaling.Thermal.Length
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (W : NonGaussian.Bridge.Graph I E) {Q : I → ℝ} (x b : I)

section
variable (Q : I → ℝ)

/-- The terminal graph contributes its remaining response. No
holding time at or after the first arrival at b is read. -/
def window (x b : I) (P : α → I) (A : Finset α) : ℝ≥0∞ :=
  Arrival.enter W Q x (· = b) fun _ r =>
    ENNReal.ofReal (response W r b b * Label.clock Q A P r)

/-- The real time at one physical site, with the mass of the path retained. -/
def point (x b i : I) : ℝ :=
  (Arrival.enter W Q x (· = b) fun _ r =>
    ENNReal.ofReal (response W r b b * (Q i - r i))).toReal

end

theorem point_nonneg (Q : I → ℝ) (x b i : I) : 0 ≤ point W Q x b i :=
  ENNReal.toReal_nonneg

theorem marked_le (hq : 0 ≤ Q) (hu : Q ≤ 1) (i : I) :
    (Arrival.enter W Q x (· = b) fun _ r =>
      ENNReal.ofReal (response W r b b * (Q i - r i))) ≤ ENNReal.ofReal (response W Q x b) := by
  refine le_trans ?_ (Arrival.visit_le W (B := (· = b)) hq)
  rw [Arrival.visit_self W hq]
  refine Arrival.enter_mono W hq fun j hj r hr _ _ => ?_
  rw [hj]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (response_nonneg ..)
    ((sub_le_self _ (hr i)).trans (hu i)))

theorem point_le (hq : 0 ≤ Q) (hu : Q ≤ 1) (i : I) :
    point W Q x b i ≤ response W Q x b :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (marked_le W x b hq hu i)).trans_eq
    (ENNReal.toReal_ofReal (response_nonneg ..))

theorem window_eq (hq : 0 ≤ Q) (hu : Q ≤ 1) (P : α → I) (A : Finset α) :
    window W Q x b P A = ENNReal.ofReal (∑ i ∈ A, point W Q x b (P i)) := by
  let M (i : α) (_ : I) (r : I → ℝ) :=
    ENNReal.ofReal (response W r b b * (Q (P i) - r (P i)))
  have hm (i j) : Measurable (M i j) :=
    ((continuous_response W b b).mul (continuous_const.sub (continuous_apply _))).measurable.ennreal_ofReal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => point_nonneg ..)]
  refine Eq.trans ?_ ((Arrival.enter_sum W (q := Q) (a := x) (A := (· = b)) A hm).trans ?_)
  · have he (j r) (hr : r ≤ Q) : ENNReal.ofReal (response W r b b * Label.clock Q A P r) =
        ∑ i ∈ A, M i j r := by
      rw [Label.clock,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg (response_nonneg W r b b) (sub_nonneg.mpr (hr (P i))))]
    exact le_antisymm (Arrival.enter_mono W hq fun j _ r _ hr _ => (he j r hr).le)
      (Arrival.enter_mono W hq fun j _ r _ hr _ => (he j r hr).ge)
  exact Finset.sum_congr rfl fun i _ =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (marked_le W x b hq hu (P i)))).symm

theorem window_mono (hq : 0 ≤ Q) (P : α → I) {A B : Finset α} (hs : A ⊆ B) :
    window W Q x b P A ≤ window W Q x b P B := by
  refine Arrival.enter_mono W hq fun _ _ r _ hr _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ (response_nonneg ..))
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => sub_nonneg.mpr (hr (P i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
end
