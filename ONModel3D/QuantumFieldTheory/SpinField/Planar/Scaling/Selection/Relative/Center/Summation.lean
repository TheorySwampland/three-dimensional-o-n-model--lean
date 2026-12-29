module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Constant

/-! Absolute summability in every layer and moment bound gives a
genuine sum in the common space of test coefficients. The argument
uses the Hilbert limit and lower bounds from finite layer sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test

open Reference MeasureTheory Finset Filter
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Restart.Layer (slice_hasSum finite_lp series_lp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {p k : ℕ} {f : ℕ → LocalTest.regular hk}

theorem lp_le (hp : 2 ≤ p) (x : LocalTest.regular hk) :
    lpNorm x.val p q.toMeasure ≤ size hk 0 p x.val := by
  have hs := slice_hasSum hk x
  have ht := series hk x 0 p hp
  simp only [Orbit.weight,pow_zero,one_mul] at ht
  have hh := series_lp (by omega : 1 ≤ p) hs.summable
    (fun j => (slice_moment hk j (LocalTest.regular_moment x p) (by omega)).1) ht
  rw [hs.tsum_eq] at hh
  simpa only [size,price,Orbit.weight,pow_zero,one_mul] using hh.2

theorem norm_le (x : LocalTest.regular hk) : ‖x.val‖ ≤ size hk 0 2 x.val :=
  (two_le le_rfl (LocalTest.regular_moment x 2)).trans (lp_le le_rfl x)

theorem summable_norm (h : Summable fun n => size hk 0 2 (f n).val) :
    Summable (fun n => ‖(f n).val‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_le (f n)) h

theorem sum_bound (hp : 2 ≤ p) (hs : Summable fun n => (f n).val)
    (h : Summable fun n => size hk k p (f n).val) (J : ℕ) :
    ∑ j ∈ range J, price hk k p (∑' n, (f n).val) j ≤ ∑' n, size hk k p (f n).val := by
  let P := fun g : Hilbert q => ∑ j ∈ range J, price hk k p g j
  have hP : Continuous P :=
    continuous_finsetSum _ fun j _ => continuous_price hk j k p (by omega)
  refine le_of_tendsto' ((hP.tendsto _).comp hs.hasSum.tendsto_sum_nat) fun n => ?_
  change P (∑ r ∈ range n, (f r).val) ≤ _
  refine le_trans ?_ (h.sum_le_tsum (range n) fun _ _ => size_nonneg ..)
  refine le_trans ?_ (sum_le_sum fun r _ =>
    ((total hk k p hp (f r)).summable.sum_le_tsum (range J)
      (fun _ _ => price_nonneg ..)).trans_eq (total hk k p hp (f r)).tsum_eq)
  unfold P
  rw [sum_comm (s := range n)]
  apply sum_le_sum
  intro j _
  simp only [price,map_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (finite_lp _ _ (by omega) fun r _ =>
    (slice_moment hk j (LocalTest.regular_moment (f r) p) (by omega)).1)
    (zero_le_one.trans (weight_one ..))

theorem regular_sum (h : ∀ k p : ℕ, 2 ≤ p → Summable fun n => size hk k p (f n).val) :
    (∑' n, (f n).val) ∈ LocalTest.regular hk := by
  have hs := summable_norm (h 0 2 le_rfl)
  constructor
  · apply LocalTest.of_summable
    · simp_rw [ContinuousLinearMap.map_tsum _ hs.of_norm]
      exact tendsto_tsum_of_dominated_convergence hs (fun n => (f n).property.1.1)
        (.of_forall fun j n => (source hk).localize_norm (cubes.box j) (f n).val)
    intro k
    have hw := summable_of_sum_range_le (price_nonneg hk k 2 (∑' n, (f n).val))
      (sum_bound le_rfl hs.of_norm (h k 2 le_rfl))
    refine hw.congr fun j => ?_
    change Orbit.weight k j * lpNorm ((source hk).slice cubes j (∑' n, (f n).val)) (↑(2:ℕ)) q.toMeasure =
      Orbit.weight k j * ‖(source hk).slice cubes j (∑' n, (f n).val)‖
    rw [← toReal_eLpNorm,Nat.cast_ofNat,Lp.norm_def]
  intro p
  rcases le_total p 2 with hp|hp
  · exact (Lp.memLp _).mono_exponent (by exact_mod_cast hp)
  exact (series_lp (by omega : 1 ≤ p) hs.of_norm
    (fun n => LocalTest.regular_moment (f n) p)
    (Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) (fun n => lp_le hp (f n)) (h 0 p hp))).1

theorem sum_le (hp : 2 ≤ p) (hs : Summable fun n => (f n).val)
    (h : Summable fun n => size hk k p (f n).val) :
    size hk k p (∑' n, (f n).val) ≤ ∑' n, size hk k p (f n).val := by
  have ha := summable_of_sum_range_le (price_nonneg hk k p (∑' n, (f n).val)) (sum_bound hp hs h)
  exact le_of_tendsto' ha.hasSum.tendsto_sum_nat (sum_bound hp hs h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test
end
