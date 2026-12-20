module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hellinger control of the sparse product law. The affinity factors
over the sites. Each squared root difference costs the observation
rate times the squared difference of the success probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Real

variable {Ω I : Type*} [Fintype Ω] {P Q : Ω → ℝ}

private theorem square_gap_eq (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hp : ∑ x, P x = 1) (hq : ∑ x, Q x = 1) :
    (∑ x, (√(P x) - √(Q x))^2) = 2 * (1 - ∑ x, √(P x) * √(Q x)) := by
  have he (x : Ω) : (√(P x) - √(Q x))^2 = P x + Q x - 2 * (√(P x) * √(Q x)) := by
    rw [sub_sq,sq_sqrt (hP x),sq_sqrt (hQ x)]
    ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hp,hq]
  ring

private theorem abs_expectation_sub_le (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hp : ∑ x, P x = 1) (hq : ∑ x, Q x = 1) (h : Ω → ℝ) (hh : ∀ x, |h x| ≤ 1) :
    |(∑ x, P x * h x) - ∑ x, Q x * h x| ≤ 2 * √(∑ x, (√(P x) - √(Q x))^2) := by
  have hplus : √(∑ x, (√(P x) + √(Q x))^2) ≤ 2 := by
    refine sqrt_le_iff.mpr ⟨zero_le_two,?_⟩
    calc
      _ ≤ ∑ x, 2 * (P x + Q x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith only [sq_sqrt (hP x),sq_sqrt (hQ x),sq_nonneg (√(P x) - √(Q x))]
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,hp,hq]; norm_num
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, (√(P x) + √(Q x)) * |√(P x) - √(Q x)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← sub_mul,abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hh x)).trans_eq ?_
      rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg (P x)) (sqrt_nonneg (Q x))),
        ← abs_mul,← sq_sub_sq,sq_sqrt (hP x),sq_sqrt (hQ x)]
    _ ≤ _ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun x => √(P x) + √(Q x))
        (fun x => |√(P x) - √(Q x)|)).trans ?_
      simp only [sq_abs]
      exact mul_le_mul_of_nonneg_right hplus (sqrt_nonneg _)

private theorem one_sub_product_le_sum (A : I → ℝ) (ha : ∀ i, 0 ≤ A i)
    (hb : ∀ i, A i ≤ 1) (s : Finset I) :
    1 - ∏ i ∈ s, A i ≤ ∑ i ∈ s, (1 - A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, (1 - A j) := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hb j)
    have h := (mul_le_mul_of_nonneg_left ih (ha i)).trans (mul_le_of_le_one_left hs (hb i))
    linarith only [h]

variable [Fintype I] [DecidableEq I] {p a η t R : ℝ}

/-- The squared Hellinger distance of the two product laws is bounded
by the sum of the one-site squared distances. -/
theorem recordHellinger_le_sum (hp : p ∈ Set.Icc 0 1) {P Q : I → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc 0 1) (hQ : ∀ i, Q i ∈ Set.Icc 0 1) :
    (∑ ω, (√(recordWeight p P ω) - √(recordWeight p Q ω))^2) ≤
      ∑ i, ∑ r, (√(weight p (P i) r) - √(weight p (Q i) r))^2 := by
  let A (i : I) := ∑ r, √(weight p (P i) r) * √(weight p (Q i) r)
  have ha (i : I) : 0 ≤ A i := Finset.sum_nonneg fun _ _ => by positivity
  have he (i : I) : (∑ r, (√(weight p (P i) r) - √(weight p (Q i) r))^2) =
      2 * (1 - A i) :=
    square_gap_eq (weight_nonneg hp (hP i)) (weight_nonneg hp (hQ i))
      (sum_weight _ _) (sum_weight _ _)
  have hb (i : I) : A i ≤ 1 := by
    have hn : 0 ≤ 2 * (1 - A i) := by
      rw [← he]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hprod : (∑ ω, √(recordWeight p P ω) * √(recordWeight p Q ω)) = ∏ i, A i := by
    unfold A
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [recordWeight,recordWeight,sqrt_prod _ (fun i _ => weight_nonneg hp (hP i) (ω i)),
      sqrt_prod _ (fun i _ => weight_nonneg hp (hQ i) (ω i)),Finset.prod_mul_distrib]
  rw [square_gap_eq (recordWeight_nonneg hp hP) (recordWeight_nonneg hp hQ)
    (sum_recordWeight p P) (sum_recordWeight p Q),hprod]
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (one_sub_product_le_sum A ha hb _) zero_le_two

private theorem sqrt_diff_sq_le {x y : ℝ} (hη : 0 < η) (hx : η ≤ x) (hy : η ≤ y) :
    (√x - √y)^2 ≤ (x-y)^2 / η := by
  have hx₀ := hη.le.trans hx
  have hy₀ := hη.le.trans hy
  have hs : η ≤ (√x + √y)^2 :=
    hx.trans ((sq_sqrt hx₀).symm.trans_le
      (pow_le_pow_left₀ (sqrt_nonneg x) (le_add_of_nonneg_right (sqrt_nonneg y)) 2))
  rw [le_div_iff₀' hη]
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,← sq_sub_sq,sq_sqrt hx₀,sq_sqrt hy₀]

private theorem weightHellinger_le {u v : ℝ} (hη : 0 < η) (hR : 0 < R)
    (hu : a + R*u ∈ Set.Icc η (1-η)) (hv : a + R*v ∈ Set.Icc η (1-η)) (t : ℝ) :
    (∑ r, (√(weight (t^2/R^2) (a + R*u) r) - √(weight (t^2/R^2) (a + R*v) r))^2) ≤
      (2/η * t^2) * (u-v)^2 := by
  have hp : 0 ≤ t^2/R^2 := by positivity
  have hs {x y : ℝ} (hx : η ≤ x) (hy : η ≤ y) :
      (√(t^2/R^2 * x) - √(t^2/R^2 * y))^2 ≤ t^2/R^2 * ((x-y)^2 / η) := by
    rw [sqrt_mul hp,sqrt_mul hp,← mul_sub,mul_pow,sq_sqrt hp]
    exact mul_le_mul_of_nonneg_left (sqrt_diff_sq_le hη hx hy) hp
  have hu' : η ≤ 1 - (a + R*u) := by linarith only [hu.2]
  have hv' : η ≤ 1 - (a + R*v) := by linarith only [hv.2]
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [weight,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine (add_le_add (hs hu.1 hv.1) (hs hu' hv')).trans_eq ?_
  field_simp
  ring

/-- The dependence on the mesh scale cancels between the sparse rate
and the normalization of the signal. The test on records is arbitrary. -/
theorem abs_record_expectation_sub_le {u v : I → ℝ} (hη : 0 < η)
    (ht : 0 < t) (htR : t ≤ R)
    (hu : ∀ i, a + R * u i ∈ Set.Icc η (1-η))
    (hv : ∀ i, a + R * v i ∈ Set.Icc η (1-η))
    (h : (I → Record) → ℝ) (hh : ∀ ω, |h ω| ≤ 1) :
    |(∑ ω, recordWeight (t^2/R^2) (fun i => a + R * u i) ω * h ω) -
      ∑ ω, recordWeight (t^2/R^2) (fun i => a + R * v i) ω * h ω| ≤
      2 * √(2/η) * t * √(∑ i, (u i - v i)^2) := by
  have hR := ht.trans_le htR
  have hp : t^2/R^2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity : 0 < R^2)).mpr (pow_le_pow_left₀ ht.le htR 2)⟩
  have hsub : Set.Icc η (1-η) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc hη.le (sub_le_self _ hη.le)
  have hP (i : I) := hsub (hu i)
  have hQ (i : I) := hsub (hv i)
  refine (abs_expectation_sub_le (recordWeight_nonneg hp hP) (recordWeight_nonneg hp hQ)
    (sum_recordWeight _ _) (sum_recordWeight _ _) h hh).trans ?_
  have hg := (recordHellinger_le_sum hp hP hQ).trans
    (Finset.sum_le_sum fun i _ => weightHellinger_le hη hR (hu i) (hv i) t)
  rw [← Finset.mul_sum] at hg
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hg) zero_le_two).trans_eq ?_
  rw [sqrt_mul (by positivity : 0 ≤ 2/η * t^2),sqrt_mul (by positivity : 0 ≤ 2/η),
    sqrt_sq ht.le]
  simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
