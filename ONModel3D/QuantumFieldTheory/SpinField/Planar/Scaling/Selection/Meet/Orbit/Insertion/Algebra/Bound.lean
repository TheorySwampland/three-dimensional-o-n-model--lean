module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra.Moment

/-! Polynomial bounds are stable under finite readings and multiplication. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {f g h f' g' : ℕ → regular hk} {I : Type*}

theorem Moderate.const (f : regular hk) : Moderate (fun _ => f) := by
  intro p _
  exact ⟨0,moment p f,moment_nonneg _ _,Eventually.of_forall fun n => by simp [weight]⟩

theorem Moderate.zero (hk : K.push q = q) : Moderate (0 : ℕ → regular hk) := Moderate.const 0

theorem Moderate.add (hf : Moderate f) (hg : Moderate g) : Moderate (f+g) := by
  intro p hp
  obtain ⟨d,C,hC,hf⟩ := hf p hp
  obtain ⟨l,D,hD,hg⟩ := hg p hp
  refine ⟨d+l,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hf,hg] with n hn hm
  rw [Pi.add_apply,add_mul]
  have he : weight (d+l) n = weight d n * weight l n := pow_add _ _ _
  refine (moment_add (by omega : 1 ≤ p) _ _).trans (add_le_add (hn.trans ?_) (hm.trans ?_))
  · rw [he]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (zero_le_one.trans (weight_one _ _)) (weight_one _ _)) hC
  · rw [he]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (zero_le_one.trans (weight_one _ _)) (weight_one _ _)) hD

theorem Moderate.smul (hf : Moderate f) (c : ℝ) : Moderate (c • f) := by
  intro p hp
  obtain ⟨d,C,hC,hf⟩ := hf p hp
  refine ⟨d,‖c‖ * C,mul_nonneg (norm_nonneg _) hC,?_⟩
  filter_upwards [hf] with n hn
  rw [Pi.smul_apply,moment_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

theorem Moderate.neg (hf : Moderate f) : Moderate (-f) := by
  rw [← neg_one_smul ℝ f]
  exact hf.smul _

theorem Moderate.sub (hf : Moderate f) (hg : Moderate g) : Moderate (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Moderate.sum (s : Finset I) (u : I → ℕ → regular hk)
    (hu : ∀ i ∈ s, Moderate (u i)) :
    Moderate (fun n => ∑ i ∈ s, u i n) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using! Moderate.zero hk
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hu i (mem_insert_self ..)).add (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem Moderate.product (hf : Moderate f) (hg : Moderate g) : Moderate (productSeq f g) := by
  intro p hp
  obtain ⟨d,C,hC,hf⟩ := hf (2*p) (by omega)
  obtain ⟨l,D,hD,hg⟩ := hg (2*p) (by omega)
  refine ⟨d+l,C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [hf,hg] with n hn hm
  refine (moment_product p (f n) (g n)).trans
    ((mul_le_mul hn hm (moment_nonneg _ _) ((moment_nonneg _ _).trans hn)).trans_eq ?_)
  rw [mul_mul_mul_comm C]
  exact congrArg (C*D * ·) (pow_add _ d l).symm

theorem Moderate.observe (hf : Moderate f) (e : Estimates hk) (S : ℕ → Finset Site) :
    Moderate (observe e S f) := by
  intro p hp
  obtain ⟨d,C,hC,hf⟩ := hf p hp
  refine ⟨d,C,hC,?_⟩
  filter_upwards [hf] with n hn
  exact (moment_step e (S n) p (f n)).trans hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
