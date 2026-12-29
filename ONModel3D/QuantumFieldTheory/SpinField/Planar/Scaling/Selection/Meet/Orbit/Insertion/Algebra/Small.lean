module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra.Bound
import Mathlib.Tactic.Ring

/-! A rapidly summable error absorbs a polynomially growing multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {f g h f' g' : ℕ → regular hk} {I : Type*}

private theorem weighted (p d n : ℕ) (f : regular hk) :
    0 ≤ weight d n * moment p f :=
  mul_nonneg (zero_le_one.trans (weight_one d n)) (moment_nonneg _ _)

theorem Small.zero (hk : K.push q = q) : Small (0 : ℕ → regular hk) := by
  intro p _ d
  simp [moment_zero hk]

theorem Small.moderate (hf : Small f) : Moderate f := by
  intro p hp
  refine ⟨0,1,zero_le_one,?_⟩
  have hs : Summable fun n => moment p (f n) := by simpa [weight] using hf p hp 0
  simpa [weight] using hs.tendsto_atTop_zero.eventually_le_const zero_lt_one

theorem Small.add (hf : Small f) (hg : Small g) : Small (f+g) := by
  intro p hp d
  refine Summable.of_nonneg_of_le (fun n => weighted _ _ _ _) (fun n => ?_)
    ((hf p hp d).add (hg p hp d))
  simp only [Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (moment_add (by omega) _ _) (zero_le_one.trans (weight_one d n))

theorem Small.smul (hf : Small f) (c : ℝ) : Small (c • f) := by
  intro p hp d
  refine ((hf p hp d).mul_left ‖c‖).congr fun n => ?_
  rw [Pi.smul_apply,moment_smul,mul_left_comm]

theorem Small.neg (hf : Small f) : Small (-f) := by
  rw [← neg_one_smul ℝ f]
  exact hf.smul _

theorem Small.sub (hf : Small f) (hg : Small g) : Small (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Small.sum (s : Finset I) (u : I → ℕ → regular hk)
    (hu : ∀ i ∈ s, Small (u i)) :
    Small (fun n => ∑ i ∈ s, u i n) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using! Small.zero hk
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hu i (mem_insert_self ..)).add (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem Small.product (hf : Small f) (hg : Moderate g) : Small (productSeq f g) := by
  intro p hp d
  obtain ⟨l,C,_,hg⟩ := hg (2*p) (by omega)
  apply ((hf (2*p) (by omega) (d+l)).mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [hg] with n hn
  rw [Real.norm_of_nonneg (weighted _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left ((moment_product p (f n) (g n)).trans
    (mul_le_mul_of_nonneg_left hn (moment_nonneg _ _))) (zero_le_one.trans (weight_one d n))).trans_eq ?_
  unfold weight
  rw [pow_add]
  ring

theorem Small.observe (hf : Small f) (e : Estimates hk) (S : ℕ → Finset Site) :
    Small (observe e S f) := by
  intro p hp d
  exact Summable.of_nonneg_of_le (fun _ => weighted _ _ _ _) (fun n =>
    mul_le_mul_of_nonneg_left (moment_step e (S n) p (f n))
      (zero_le_one.trans (weight_one d n))) (hf p hp d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
