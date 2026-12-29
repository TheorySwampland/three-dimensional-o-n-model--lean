module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finitely many independently sampled magnetic answers can be
replaced at the sum of the individual errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open Finset
open Equator.Window.Ramp.Budget.Trial
open Energy.Answer (Bit)
open Stress.Fixed.Gap.Report (Test)

def probability (v : Fin 2 → ℝ) (y : Bit) : ℝ :=
  (1 + Relay.sign y.2 * v y.1) / 4

theorem probability_bounds {v : Fin 2 → ℝ} (hv : ∀ i, |v i| ≤ 1) (y : Bit) :
    0 ≤ probability v y ∧ probability v y ≤ 1/2 := by
  simpa only [probability, Energy.Answer.density, one_mul] using
    (Energy.Answer.density_bounds (m := fun _ => v) (θ := 1)
      (σ := StatisticalMechanics.PhaseDiagram.XY.aligned) (by simpa only [one_mul] using hv) y)

theorem probability_nonneg {v : Fin 2 → ℝ} (hv : ∀ i, |v i| ≤ 1) (y : Bit) :
    0 ≤ probability v y := (probability_bounds hv y).1

theorem probability_test {Ω : Type} [MeasurableSpace Ω] {v : Ω → Fin 2 → ℝ}
    (hv : ∀ i, Test (fun σ => v σ i) 1) (y : Bit) :
    Test (fun σ => probability (v σ) y) (1/2) := by
  refine ⟨(measurable_const.add ((hv y.1).1.const_mul _)).div_const _,fun σ => ?_⟩
  have h := probability_bounds (fun i => (hv i).2 σ) y
  exact (abs_of_nonneg h.1).trans_le h.2

theorem probability_mass (v : Fin 2 → ℝ) : ∑ y : Bit, probability v y = 1 := by
  simpa only [probability, Energy.Answer.density, one_mul] using
    Energy.Answer.sum_density (fun _ => v) 1 StatisticalMechanics.PhaseDiagram.XY.aligned

theorem probability_distance (v w : Fin 2 → ℝ) :
    (∑ y : Bit, |probability v y - probability w y|) = (∑ i, |v i - w i|) / 2 := by
  have h (y : Bit) :
      |probability v y - probability w y| = |v y.1 - w y.1| / 4 := by
    have e : |Relay.sign y.2| = 1 := Relay.abs_answer (fun _ => y.2) 0
    rw [show probability v y - probability w y =
        Relay.sign y.2 * (v y.1 - w y.1) / 4 by unfold probability; ring,
      abs_div, abs_mul, e, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  simp only [h,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two]
  ring

private theorem product_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Bit → ℝ)
    (hp : ∀ i, ∑ a : Bit, p i a = 1) :
    (∑ a : ι → Bit, ∏ i, p i (a i)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp only [hp, prod_const_one]

private theorem product_distance_fin (n : ℕ) (p q : Fin n → Bit → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hq : ∀ i a, 0 ≤ q i a)
    (hpm : ∀ i, ∑ a : Bit, p i a = 1) (hqm : ∀ i, ∑ a : Bit, q i a = 1) :
    (∑ a : Fin n → Bit, |(∏ i, p i (a i)) - ∏ i, q i (a i)|) ≤
      ∑ i, ∑ a : Bit, |p i a - q i a| := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let P (v : Fin n → Bit) := ∏ i : Fin n, p i.succ (v i)
    let Q (v : Fin n → Bit) := ∏ i : Fin n, q i.succ (v i)
    have hP : ∑ v, P v = 1 := product_mass (fun i : Fin n => p i.succ) (fun i => hpm i.succ)
    have hPn (v : Fin n → Bit) : 0 ≤ P v := prod_nonneg (fun i _ => hp i.succ (v i))
    have hh := ih (fun i a => p i.succ a) (fun i a => q i.succ a)
      (fun i => hp i.succ) (fun i => hq i.succ) (fun i => hpm i.succ) (fun i => hqm i.succ)
    rw [Fin.sum_univ_succ, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bit)),
      Fintype.sum_prod_type]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    calc
      _ ≤ ∑ a : Bit, ∑ v : Fin n → Bit,
          (|p 0 a-q 0 a| * P v + q 0 a * |P v-Q v|) := by
        refine sum_le_sum fun a _ => sum_le_sum fun v _ => ?_
        have he : p 0 a * P v - q 0 a * Q v =
            (p 0 a-q 0 a)*P v + q 0 a*(P v-Q v) := by ring
        rw [he]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hPn v), abs_of_nonneg (hq 0 a)]
      _ = (∑ a : Bit, |p 0 a-q 0 a|) + ∑ v : Fin n → Bit, |P v-Q v| := by
        simp_rw [sum_add_distrib, ← mul_sum, hP, mul_one]
        rw [← sum_mul, hqm, one_mul]
      _ ≤ _ := add_le_add le_rfl hh

private theorem product_distance {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → Bit → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hq : ∀ i a, 0 ≤ q i a)
    (hpm : ∀ i, ∑ a : Bit, p i a = 1) (hqm : ∀ i, ∑ a : Bit, q i a = 1) :
    (∑ a : ι → Bit, |(∏ i, p i (a i)) - ∏ i, q i (a i)|) ≤
      ∑ i, ∑ a : Bit, |p i a - q i a| := by
  classical
  let e := Fintype.equivFin ι
  let E := e.symm.arrowCongr (Equiv.refl Bit)
  rw [← Equiv.sum_comp E, ← Equiv.sum_comp e.symm]
  have he (v : Fin (Fintype.card ι) → Bit) (i : Fin (Fintype.card ι)) :
      E v (e.symm i) = v i := by simp [E]
  simp_rw [← Equiv.prod_comp e.symm, he]
  exact product_distance_fin _ (p ∘ e.symm) (q ∘ e.symm)
    (fun i => hp _) (fun i => hq _) (fun i => hpm _) (fun i => hqm _)

/-- The mean of a bounded score over an independently drawn answer table. -/
def score {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Fin 2 → ℝ) (f : (ι → Bit) → ℝ) : ℝ :=
  ∑ a, (∏ i, probability (x i) (a i)) * f a

theorem score_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Fin 2 → ℝ) (f : (ι → Bit) → ℝ)
    {B : ℝ} (hx : ∀ i j, |x i j| ≤ 1) (hf : ∀ a, |f a| ≤ B) : |score x f| ≤ B := by
  unfold score
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ a : ι → Bit, (∏ i, probability (x i) (a i)) * B)
    (sum_le_sum (fun a _ => ?_)) (le_of_eq ?_))
  · have hp : 0 ≤ ∏ i, probability (x i) (a i) :=
      prod_nonneg fun i _ => probability_nonneg (hx i) (a i)
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hf a) hp
  · rw [← sum_mul, product_mass _ fun i => probability_mass (x i),one_mul]

theorem score_test {ι : Type*} {Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {x : Ω → ι → Fin 2 → ℝ} {f : (ι → Bit) → ℝ} {B : ℝ}
    (hx : ∀ i j, Test (fun σ => x σ i j) 1) (hf : ∀ a, |f a| ≤ B) :
    Test (fun σ => score (x σ) f) B :=
  ⟨Finset.measurable_sum _ fun a _ => (Finset.measurable_prod _ fun i _ =>
    (probability_test (hx i) (a i)).1).mul_const _,fun σ =>
      score_bound (x σ) f (fun i j => (hx i j).2 σ) hf⟩

theorem score_distance {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → Fin 2 → ℝ) (f : (ι → Bit) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i j, |x i j| ≤ 1) (hy : ∀ i j, |y i j| ≤ 1)
    (hf : ∀ a, |f a| ≤ B) :
    |score x f - score y f| ≤ (∑ i, ∑ j, |x i j - y i j|) * (B/2) := by
  unfold score
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ a : ι → Bit, |(∏ i, probability (x i) (a i)) - ∏ i, probability (y i) (a i)| * B)
    (sum_le_sum (fun a _ => ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)
  · rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (product_distance (fun i => probability (x i)) (fun i => probability (y i))
      (fun i => probability_nonneg (hx i)) (fun i => probability_nonneg (hy i))
      (fun i => probability_mass (x i)) (fun i => probability_mass (y i))) hB).trans_eq ?_
    simp_rw [probability_distance]
    rw [← Finset.sum_div]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
end
