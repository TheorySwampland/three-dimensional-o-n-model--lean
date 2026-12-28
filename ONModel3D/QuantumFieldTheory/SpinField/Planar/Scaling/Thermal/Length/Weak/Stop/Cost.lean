module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Admission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Charge

/-! Compare the loss measured at each entrance with the loss from the initial table, then read one common charge at the stopping table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Chain Loss Current.Twist.Row
open scoped ENNReal

namespace Stop

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (q₀ : I → ℝ) (P : Site → I) (s t : ℕ) {r : I → ℝ}

def terminal (z : Site) (u : I → ℝ) :=
  ENNReal.ofReal (damage G q₀ (Jump.tile t z) P u)

omit [DecidableEq I] in
theorem terminal_measurable (z : Site) : Measurable (terminal G q₀ P t z) :=
  (damage_continuous G q₀ (Jump.tile t z) P).measurable.ennreal_ofReal

omit [DecidableEq I] in
theorem terminal_anti (z : Site) : Antitone (terminal G q₀ P t z) :=
  fun _ _ hu => ENNReal.ofReal_le_ofReal (damage_anti G q₀ (Jump.tile t z) P hu)

theorem debit_le_flow (q : I → ℝ) (b : I) (d : (I → ℝ) → ℝ) (ε : ℝ)
    (z : Site) (y : I) (hr : 0 ≤ r) (he : r ≤ q₀) :
    Jump.debit G q b d ε P s t z y r ≤ if d (Function.update r b (q b)) ≤ ε
      then flow G (box (3*s)) P (terminal G q₀ P t z) y r else 0 := by
  rw [Jump.debit_eq G q b d ε P s t z y hr]
  split
  · refine le_trans (le_of_eq ?_) (flow_mono G (box (3*s)) P hr
      (terminal_measurable G r P t z) (terminal_measurable G q₀ P t z) ?_ y)
    · exact Finset.sum_congr rfl fun v _ => Jump.ofReal_loss G (Jump.tile t z) P y (P v) hr
    intro u _ _
    apply ENNReal.ofReal_le_ofReal
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      sub_le_sub (response_mono G he _ _) le_rfl
  · exact le_rfl

theorem flow_charge (B : Finset Site) (f : Site → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hr : 0 ≤ r) (he : r ≤ q₀) (y : I) :
    flow G (box (3*s)) P (value B f (terminal G q₀ P t)) y r =
      ENNReal.ofReal (Jump.charge B f G P (box (3*s)) P (Jump.tile t) (fun _ => q₀) r y) := by
  have hn (z v : Site) : 0 ≤ see G r y (P v) (damage G q₀ (Jump.tile t z) P) :=
    integral_nonneg_of_ae ((Marked.law_bound G y (P v) hr).mono fun _ h =>
      damage_nonneg G q₀ (Jump.tile t z) P (h.2.trans he))
  unfold value
  rw [flow_sum G (box (3*s)) P r B (fun z => ENNReal.ofReal (f z))
    (terminal_measurable G q₀ P t) y, Jump.charge, ENNReal.ofReal_sum_of_nonneg
      (fun z _ => mul_nonneg (hf z) (Finset.sum_nonneg fun v _ => hn z v))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ENNReal.ofReal_mul (hf z), ENNReal.ofReal_sum_of_nonneg (fun v _ => hn z v)]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hc := damage_continuous G q₀ (Jump.tile t z) P
  unfold terminal see
  rw [Marked.law_total G r y (P v) hc.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal (integrable_end G hr y (P v) hc)
      ((Marked.law_bound G y (P v) hr).mono fun _ h =>
        damage_nonneg G q₀ (Jump.tile t z) P (h.2.trans he))]

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
