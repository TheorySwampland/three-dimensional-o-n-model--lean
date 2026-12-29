module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation

/-! The common tilted redraw produces one probability vector for
every finite output partition, including when the joint test is signed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset MeasureTheory
open Scaling.Thermal.Infrared.Panel.Coupling (Refresh)
open Scaling.Equator.Window.Ramp.Dual

variable {J Ω E I : Type} [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    {R : Agreement J Ω} {P : Measure Ω} {A B C : Finset J}
    (w : Refresh R P B E) (u : Test Ω) {g : Ω → I}

def probability (g : Ω → I) (i : I) : Ω → ℝ :=
  w.predict u (mark g i)

omit [MeasurableSpace Ω] [DecidableEq J] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem mark_sum (g : Ω → I) [Fintype I] (x : Ω) : ∑ i, mark g i x = 1 := by
  classical
  rw [sum_eq_single (g x)]
  · simp [mark]
  · intro i _ hi
    simp [mark,Ne.symm hi]
  · simp

omit [DecidableEq J] [Fintype I] in
theorem probability_measurable (hg : Measurable g) (i : I) :
    Measurable (probability w u g i) :=
  w.measurable_predict u (mark_measurable hg i)

omit [DecidableEq J] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem probability_nonneg (i : I) (x : Ω) : 0 ≤ probability w u g i x :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (mark_unit ..).1)
    (w.positive u x).le

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem probability_uses (hu : Uses R (A ∪ B) u.f) (hg : ∀ x y, (∀ j ∈ B, R j x y) → g x = g y) (i : I) :
    Uses R A (probability w u g i) := by
  apply w.prediction_uses hu
  intro x y hxy
  change (g ⁻¹' {i}).indicator (fun _ => (1:ℝ)) x =
    (g ⁻¹' {i}).indicator (fun _ => (1:ℝ)) y
  by_cases hx : g x = i
  · have hy : g y = i := (hg x y hxy).symm.trans hx
    simp [hx,hy]
  · have hy : g y ≠ i := fun he => hx ((hg x y hxy).trans he)
    simp [hx,hy]

omit [DecidableEq J] in
theorem probability_sum (hg : Measurable g) (x : Ω) : ∑ i, probability w u g i x = 1 := by
  simp only [probability,Refresh.predict,← sum_div]
  rw [← integral_finsetSum _ fun i _ => w.int_mark u x (mark_measurable hg i)
    (fun ω => (abs_of_nonneg (mark_unit g i ω).1).trans_le (mark_unit g i ω).2)]
  simp only [← mul_sum,mark_sum,mul_one]
  change w.mass u x / w.mass u x = 1
  exact div_self (w.positive u x).ne'

theorem predict_select (hg : Measurable g) (hi : Disjoint C B)
    {H : I → Ω → ℝ} (hH : ∀ i, Uses R C (H i)) (x : Ω) :
    w.predict u (fun x => H (g x) x) x = ∑ i, H i x * probability w u g i x := by
  have hsum (z : E) : H (g (w.put (x,z))) (w.put (x,z)) =
      ∑ i, H i x * mark g i (w.put (x,z)) := by
    classical
    rw [w.unchanged (hH _) hi]
    symm
    rw [sum_eq_single (g (w.put (x,z)))]
    · simp [mark]
    · intro i _ h
      simp [mark,Ne.symm h]
    · simp
  unfold Refresh.predict
  simp_rw [hsum,mul_sum]
  rw [integral_finsetSum _ fun i _ => ?_]
  · simp only [probability,Refresh.predict,← mul_div_assoc,← sum_div]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)
  · have hm := w.int_mark u x (mark_measurable hg i)
      (fun ω => (abs_of_nonneg (mark_unit g i ω).1).trans_le (mark_unit g i ω).2)
    simpa only [← mul_assoc,mul_comm (H i x)] using hm.const_mul (H i x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
