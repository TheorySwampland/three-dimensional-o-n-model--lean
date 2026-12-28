module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Last

/-! Discarding paths for the additional clock test costs only
the field time outside the exceptional set, divided by the unit
of time. The first test may be any measurable damage reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open NonGaussian.Bridge (History arrival arrival_const_mul arrival_sum arrival_mono continuous_response)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak.Loss (kept)
open Twist.Row.Label (clock continuous_clock)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) {q : I → ℝ} {d : (I → ℝ) → ℝ}

private theorem arrival_bound {F H J : History I → ℝ≥0∞} {c : ℝ≥0∞}
    (hq : 0 ≤ q) (a b : I) (u : List I)
    (hf : Measurable F) (hh : Measurable H) (hj : Measurable J)
    (h : ∀ r, c * F r ≤ c * H r + J r) :
    c * arrival G q a b u F ≤ c * arrival G q a b u H + arrival G q a b u J := by
  let R (i : Bool) := if i then (fun r => c * H r) else J
  have hm (i) : Measurable (R i) := by
    cases i
    · exact hj
    exact hh.const_mul _
  have he := arrival_sum G Finset.univ q a b u hm
  simp only [Fintype.sum_bool,R,ite_true,Bool.false_eq_true,ite_false,
    arrival_const_mul G q a b u c hh] at he
  rw [← he,← arrival_const_mul G q a b u c hf]
  exact arrival_mono G hq fun t _ _ _ => h t

theorem markov (hq : 0 ≤ q) (a b : I) (T : I → Prop)
    (hd : Measurable d) (ε : ℝ) (P : Site → I) (s t : ℕ) (A : Finset Site) :
    ENNReal.ofReal (Volume.unit t) * kept G q a b T d ε ≤
      ENNReal.ofReal (Volume.unit t) * kept G q a b T (gate d ε q P s t A) 0 +
        Weak.window G q a b P (Weak.region s t \ A) := by
  rw [kept,kept,Weak.window,Arrival.enter,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
    ← Summable.tsum_add (CompleteLattice.summable) (CompleteLattice.summable)]
  refine tsum_le_tsum fun p => ?_
  by_cases h : ∃ i ∈ p.val.1, T i
  · have he : p.val.2 = b := p.property.1
    simp only [Arrival.mark,ite_eq_left h,one_mul,he]
    have hzero : Measurable (fun r : History I => r 0) := measurable_pi_apply 0
    have hr := (continuous_response G b b).measurable.comp hzero
    have hu := (continuous_clock q (Weak.region s t \ A) P).measurable.comp hzero
    have hg := gate_measurable ε q P s t A hd
    refine arrival_bound G hq a b p.val.1
      (Measurable.ite (measurableSet_le (hd.comp hzero) measurable_const)
        hr.ennreal_ofReal measurable_const)
      (Measurable.ite (measurableSet_le (hg.comp hzero) measurable_const)
        hr.ennreal_ofReal measurable_const)
      (hr.mul hu).ennreal_ofReal ?_
    intro r
    by_cases hr' : d (r 0) ≤ ε
    · rw [ite_eq_left hr']
      by_cases hc : clock q (Weak.region s t \ A) P (r 0) ≤ Volume.unit t
      · rw [ite_eq_left ((gate_le d ε q P s t A).mpr ⟨hr',hc⟩)]
        exact le_add_of_nonneg_right zero_le
      refine le_trans ?_ (le_add_self)
      rw [ENNReal.ofReal_mul (Bridge.response_nonneg ..),mul_comm]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_not_ge hc)) _
    rw [ite_eq_right hr',mul_zero]
    exact zero_le
  simp only [Arrival.mark,ite_eq_right h,zero_mul,mul_zero,zero_add]
  exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
