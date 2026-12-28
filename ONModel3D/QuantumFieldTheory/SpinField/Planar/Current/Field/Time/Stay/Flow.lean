module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Before
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.After

/-! Pass the two deterministic clock inequalities through the
ordinary continuation kernel. The selected weights remain fixed
throughout that continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open Twist.Row.Jump (tile normal normal_pos)
open Twist.Row.Label (clock continuous_clock)
open Scaling.Thermal.Length.Weak
open Scaling.Thermal.Length.Weak.Stop (value flow)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (P : Site → I) {s t : ℕ} {Z A : Finset Site} {q r : I → ℝ}

omit [DecidableEq I] in
theorem time_measurable (q : I → ℝ) (t : ℕ) (z : Site) : Measurable (time q P t z) :=
  (continuous_clock q _ P).measurable.ennreal_ofReal

theorem debit_le (Q : I → ℝ) (b : I) (D : (I → ℝ) → ℝ) (s t : ℕ) (z : Site)
    (y : I) (hr : 0 ≤ r) (he : r ≤ q) :
    debit G Q b D P s t z y r ≤ if D (Function.update r b (Q b)) ≤ 0 then
      flow G (box (3*s)) P (time q P t z) y r else 0 := by
  rw [debit_eq G Q b D P s t z y hr]
  split
  · refine le_trans (le_of_eq ?_) (Stop.flow_mono G (box (3*s)) P hr
      (time_measurable P r t z) (time_measurable P q t z) ?_ y)
    · exact (flow_read G y _ P hr (continuous_clock r (tile t z) P)
        (fun _ _ hu => clock_nonneg _ _ hu)).symm
    exact fun _ _ _ => ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum fun i _ => sub_le_sub (he (P i)) le_rfl)
  exact le_rfl

theorem flow_scale (D : Finset Site) (c : ℝ≥0∞) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F)
    (y : I) (r : I → ℝ) :
    flow G D P (fun u => c * F u) y r = c * flow G D P F y r := by
  simpa only [Finset.sum_singleton] using
    Stop.flow_sum G D P r {()} (fun _ => c) (M := fun _ => F) (fun _ => hf) y

theorem step (hs : 1 ≤ s) (hD : 7*t ≤ s) (hz : Z ⊆ box (2*s))
    (ha : A ⊆ Weak.region s t) (hr : 0 ≤ r) (he : r ≤ q)
    (hc : clock q (Weak.region s t \ A) P r ≤ Volume.unit t + 1) (j : I) :
    flow G (box (3*s)) P (value Z (Choose.weight s) (time q P t)) j r ≤
      flow G (box (3*s)) P (allowance q P s t A) j r + later G P s t Z j r := by
  have hm := (measured_continuous (box (3*s)) P (share s t Z) r).measurable.ennreal_ofReal
  have hf := allowance_measurable P q s t A
  rw [later,receipt_flow G j _ P hr (fun i _ => share_nonneg hs t Z i),
    ← flow_scale G P _ _ hm,← Stop.flow_add G _ P r hf (hm.const_mul _)]
  exact Stop.flow_mono G _ P hr (Stop.measurable_value _ _ (time_measurable P q t))
    (hf.add (hm.const_mul _)) (fun _ _ hp => before_add P hs hD hz ha he hp hc) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
