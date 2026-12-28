module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Cover

/-! The same two tests are imposed on the field path and the
ordinary first approaches. At an ordinary arrival, restore only
the ghost coordinate for the test, keeping the graph erased when
reading the remaining time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open Twist.Row.Label (clock continuous_clock)
open Twist.Row.Jump (tile)
open scoped ENNReal

variable {I E : Type} (d : (I → ℝ) → ℝ) (ε : ℝ) (q : I → ℝ) (P : Site → I)
  (s t : ℕ) (A : Finset Site)

def gate (r : I → ℝ) :=
  max (d r - ε) (clock q (Weak.region s t \ A) P r - Volume.unit t)

theorem gate_le {r : I → ℝ} :
    gate d ε q P s t A r ≤ 0 ↔ d r ≤ ε ∧ clock q (Weak.region s t \ A) P r ≤ Volume.unit t := by
  simp only [gate,max_le_iff,sub_nonpos]

variable {d} in
theorem gate_antitone (hd : Antitone d) : Antitone (gate d ε q P s t A) :=
  fun _ _ h => max_le_max (sub_le_sub (hd h) le_rfl)
    (sub_le_sub (Finset.sum_le_sum fun i _ => sub_le_sub le_rfl (h (P i))) le_rfl)

variable {d} in
theorem gate_measurable [Fintype I] (hd : Measurable d) :
    Measurable (gate d ε q P s t A) :=
  (hd.sub_const ε).max ((continuous_clock q _ P).measurable.sub_const _)

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (q : I → ℝ) (b : I) (D : (I → ℝ) → ℝ) (P : Site → I) (s t : ℕ)

def debit (z : Site) (j : I) (r : I → ℝ) : ℝ≥0∞ :=
  if D (Function.update r b (q b)) ≤ 0 then
    ENNReal.ofReal (∑ v ∈ box (3*s), ∑ i ∈ tile t z, mark G j (P v) (P i) r)
  else 0

theorem debit_eq (z : Site) (j : I) {r : I → ℝ} (hr : 0 ≤ r) :
    debit G q b D P s t z j r = if D (Function.update r b (q b)) ≤ 0 then
      ENNReal.ofReal (Volume.total G (box (3*s)) P j r (tile t z)) else 0 := by
  unfold debit Volume.total
  split
  · congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold clock
    rw [Bridge.Chain.see_sum G hr j (P v) (tile t z) (f := fun i u => r (P i) - u (P i))
      (fun _ => continuous_const.sub (continuous_apply _))]
    exact Finset.sum_congr rfl fun i _ => mark_eq G _ _ hr _
  rfl

omit [Fintype I] in
theorem continuous_reset : Continuous (fun r : I → ℝ => Function.update r b (q b)) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = b
  · simp only [h,Function.update_self]; exact continuous_const
  simp only [Function.update_of_ne h]
  exact continuous_apply _

variable {D} in
theorem debit_measurable (hD : Measurable D) (P : Site → I) (s t : ℕ)
    (z : Site) (j : I) : Measurable (debit G q b D P s t z j) :=
  Measurable.ite (measurableSet_le (hD.comp (continuous_reset q b).measurable) measurable_const)
    (Measurable.ennreal_ofReal (Finset.measurable_sum _ fun _ _ =>
      Finset.measurable_sum _ fun _ _ => mark_measurable ..)) measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
