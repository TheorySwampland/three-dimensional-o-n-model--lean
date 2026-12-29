module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Score

/-! Replacing the local spin label by its digital approximation does
not affect the score, even when the exterior alphabet grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory
open Recovery.Separation.Transfer (Square Vanishes)
open Recovery.Relay.Label (decode decode_unit)
open Redraw (flag)
open scoped Topology

variable {Ω : Type*} {D : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν]
    {B : Type} [Fintype B] [DecidableEq B] {N : ℕ}
    {a : Ω → B → Fin (N+1)} {f : ℕ → Ω → B → Fin (N+1)}

private theorem vanish_decode
    (h : ∀ i, Square ν (fun n x => flag i (f n x)) (fun x => flag i (a x))) (k : B) :
    Vanishes ν (fun n x => decode N (f n x k) - decode N (a x k)) := by
  let u : Ω → Unit := fun _ => ()
  have hu (i : Unit) : Square ν (fun _ x => flag i (u x)) (fun x => flag i (u x)) :=
    ⟨memLp_const _,fun _ => memLp_const _,by simp⟩
  exact Redraw.label_vanishes (Q := fun _ => u) (b := u) h hu (fun p => decode N (p.1 k))

theorem eventually_score (b : Ω → B) (ha : Measurable a)
    (h : ∀ i, Square ν (fun n x => flag i (f n x)) (fun x => flag i (a x)))
    {ε : ℝ} (he : 0 < ε)
    (hs : (∑ k, ∫ x, |Recovery.Relay.Label.forecast ν D b k x - decode N (a x k)| ∂ν) ≤ ε) :
    ∀ᶠ n in atTop,
      (∑ k, ∫ x, |Recovery.Relay.Label.forecast ν D b k x - decode N (f n x k)| ∂ν) ≤ ε+ε := by
  let X (k : B) := Recovery.Relay.Label.forecast ν D b k
  let E (k : B) (n : ℕ) (x : Ω) := decode N (f n x k) - decode N (a x k)
  have hv (k : B) : Vanishes ν (E k) := vanish_decode h k
  have ht : Tendsto (fun n => ∑ k, ∫ x, |E k n x| ∂ν) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => (hv k).2)
  filter_upwards [ht.eventually_lt_const he] with n hn
  refine le_trans ?_ (add_le_add hs hn.le)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hi : Integrable (fun x => decode N (a x k)) ν :=
    Integrable.of_bound ((measurable_of_countable (decode N)).comp
      ((measurable_pi_apply k).comp ha)).aestronglyMeasurable 1
        (.of_forall fun x => (Real.norm_of_nonneg (decode_unit N _).1).trans_le (decode_unit N _).2)
  have hj : Integrable (fun x => X k x - decode N (a x k)) ν :=
    (show Integrable (X k) ν from integrable_condExp).sub hi
  rw [← integral_add hj.abs ((hv k).1 n).abs]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hj.abs.add ((hv k).1 n).abs)
    (.of_forall fun x => ?_)
  exact (abs_sub_le _ (decode N (a x k)) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
