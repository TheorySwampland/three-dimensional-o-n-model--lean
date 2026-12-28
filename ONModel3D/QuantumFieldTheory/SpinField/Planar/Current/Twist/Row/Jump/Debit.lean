module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! A measurable reading of ordinary bridge loss, tested only
before the budget is exhausted. Computing the terminal contribution
with one fixed test makes measurability in the starting radii direct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory NonGaussian.Bridge Chain
open Scaling.Thermal.Length.Weak.Loss (damage damage_continuous damage_nonneg)
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (T : Finset α) (P : α → I) (y v : I) {r : I → ℝ}

theorem ofReal_loss (hr : 0 ≤ r) :
    ENNReal.ofReal (loss G r T P y v) =
      Marked.total G r y v (fun u => ENNReal.ofReal (damage G r T P u)) := by
  have hc := damage_continuous G r T P
  rw [loss, Marked.law_total G r y v hc.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal (integrable_end G hr y v hc)
      ((Marked.law_bound G y v hr).mono fun _ h => damage_nonneg G r T P h.2)]

def windowMass (r : I → ℝ) := ∑ i ∈ T, ∑ j ∈ T, response G r (P i) (P j)

omit [DecidableEq I] in
private theorem continuous_mass : Continuous (windowMass G T P) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_response ..

def debitValue (r : I → ℝ) :=
  ENNReal.ofReal (response G r y v * windowMass G T P r -
    (Marked.total G r y v (fun u => ENNReal.ofReal (windowMass G T P u))).toReal)

private theorem value_measurable : Measurable (debitValue G T P y v) := by
  have hm := (continuous_mass G T P).measurable
  have he : Measurable fun r =>
      Marked.total G r y v (fun u => ENNReal.ofReal (windowMass G T P u)) :=
    Measurable.tsum fun w => Marked.measurable_read G y v hm.ennreal_ofReal w
  exact (((continuous_response G y v).measurable.mul hm).sub he.ennreal_toReal).ennreal_ofReal

private theorem value_eq (hr : 0 ≤ r) : debitValue G T P y v r = ENNReal.ofReal (loss G r T P y v) := by
  have hc := continuous_mass G T P
  have hn (t : History I) : 0 ≤ windowMass G T P (t 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => response_nonneg ..
  have hm' : Measurable (fun t : History I => windowMass G T P (t 0)) :=
    hc.measurable.comp (measurable_pi_apply 0)
  have hm : (Marked.total G r y v (fun u => ENNReal.ofReal (windowMass G T P u))).toReal =
      see G r y v (windowMass G T P) := by
    rw [Marked.law_total G r y v hc.measurable.ennreal_ofReal, see,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) hm'.aestronglyMeasurable]
  have h : damage G r T P = (fun u => windowMass G T P r - windowMass G T P u) := by
    funext u
    simp only [damage,windowMass,Finset.sum_sub_distrib]
  change _ = ENNReal.ofReal (see G r y v (damage G r T P))
  rw [debitValue,hm,h,see_sub G hr y v continuous_const hc,see_const G hr]

variable (q : I → ℝ) (b : I) (d : (I → ℝ) → ℝ) (ε : ℝ) (P : Site → I) (s t : ℕ)

def debit (z : Site) (j : I) (r : I → ℝ) : ℝ≥0∞ :=
  if d (Function.update r b (q b)) ≤ ε
  then ∑ v ∈ box (3*s), debitValue G (tile t z) P j (P v) r else 0

theorem debit_eq (z : Site) (j : I) (hr : 0 ≤ r) :
    debit G q b d ε P s t z j r = if d (Function.update r b (q b)) ≤ ε then
      ∑ v ∈ box (3*s), ENNReal.ofReal (loss G r (tile t z) P j (P v)) else 0 := by
  simp only [debit,value_eq _ _ _ _ _ hr]

variable {d} in
theorem debit_measurable (hd : Measurable d) (ε : ℝ) (P : Site → I) (s t : ℕ)
    (z : Site) (j : I) : Measurable (debit G q b d ε P s t z j) := by
  have hu : Continuous (fun r : I → ℝ => Function.update r b (q b)) := by
    refine continuous_pi fun i => ?_
    by_cases h : i = b
    · simp only [h,Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact continuous_apply _
  exact Measurable.ite (measurableSet_le (hd.comp hu.measurable) measurable_const)
    (Finset.measurable_sum _ (fun v _ => value_measurable G (tile t z) P j (P v))) measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
