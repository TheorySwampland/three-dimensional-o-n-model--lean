module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed.Convex
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation
import Mathlib.Tactic.Abel

/-! In the third mixed moment, the three ordinary positive legs outnumber
the two negative legs of the double source. A crossing removes one
ordinary leg of each sign. The nine choices carry the same variance
factor, including when two or more sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm
open XY (evaluation)

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Finset Site} {n : ℕ}

private theorem sum_fill {A : Type} [Fintype A] (i : Fin (n+1))
    (F : (Fin (n+1) → A) → ℝ) :
    ∑ f, F f = ∑ a, ∑ f : Fin n → A, F (Fin.insertNth (α := fun _ => A) i a f) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (n+1) => A) i) F,
    Fintype.sum_prod_type]
  rfl

private theorem sum_pair {A : Type} [Fintype A] (i j : Fin (n+1))
    (F : (Fin (n+1) → A) → (Fin (n+1) → A) → ℝ) :
    (∑ f, ∑ g, F f g) =
      ∑ a, ∑ b, ∑ f : Fin n → A, ∑ g : Fin n → A,
        F (Fin.insertNth (α := fun _ => A) i a f) (Fin.insertNth (α := fun _ => A) j b g) := by
  rw [sum_fill i]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [sum_fill j (F _)]
  rw [Finset.sum_comm]

private theorem sum_subtype (D : Finset Site) (F : Site → Site → ℝ) :
    (∑ a : ↥D, ∑ b : ↥D, F a.val b.val) = ∑ a ∈ D, ∑ b ∈ D, F a b := by
  simp_rw [Finset.sum_coe_sort D (F _)]
  exact Finset.sum_coe_sort D (fun a => ∑ b ∈ D, F a b)

private def word (q : XY.Charge Site) (f g : Fin n → ↥D) : XY.Charge Site :=
  q * (∏ i, evaluation (f i).val) / (∏ i, evaluation (g i).val)

private theorem word_pair (i j : Fin (n+1)) (q : XY.Charge Site) (a b : ↥D)
    (f g : Fin n → ↥D) :
    word q (Fin.insertNth (α := fun _ => ↥D) i a f)
      (Fin.insertNth (α := fun _ => ↥D) j b g) =
      word (q * (evaluation a.val / evaluation b.val)) f g := by
  unfold word
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

private theorem iterate_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset Site)
    (n : ℕ) (q : XY.Charge Site) :
    (insertPair D evaluation)^[n] (corr ν) q =
      ∑ f : Fin n → ↥D, ∑ g : Fin n → ↥D, corr ν (word q f g) := by
  induction n generalizing q with
  | zero => simp [word]
  | succ n ih =>
    rw [Function.iterate_succ_apply', insertPair, sum_pair 0 0]
    simp only [word_pair, ← ih]
    exact (sum_subtype D (fun a b =>
      (insertPair D evaluation)^[n] (corr ν) (q * (evaluation a / evaluation b)))).symm

private theorem cross (hν : IsFreeBoundaryState β ν) (x y : Site)
    (f g : Fin 3 → ↥D) :
    let p := word (evaluation x ^ 2 / evaluation y ^ 2) f g
    corr ν p ≤ ∑ i, ∑ j, corr ν (p * evaluation (g j).val / evaluation (f i).val) *
      twoPoint ν ((f i).val - (g j).val) := by
  intro p
  have he : p / 1 = clusters [(f 0).val, (f 1).val, (f 2).val] [y,y]
      [(g 0).val, (g 1).val, (g 2).val] [x,x] := by
    simp only [p, word, div_one, Fin.prod_univ_three, clusters, labels_cons, labels_nil,
      mul_one, sq]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  have h := corr_crossing hν p 1 _ _ _ _ he (by simp)
  simpa only [corr_one, mul_one, one_mul, corr_dipole hν, legSum_cons, legSum_nil, add_zero,
    Fin.sum_univ_three, add_assoc] using h

private theorem cross_sum (hν : IsFreeBoundaryState β ν) (R : ℕ)
    (q : XY.Charge Site) (i j : Fin (n+1)) :
    (∑ f : Fin (n+1) → ↥(box R), ∑ g : Fin (n+1) → ↥(box R),
      corr ν (word q f g * evaluation (g j).val / evaluation (f i).val) *
        twoPoint ν ((f i).val - (g j).val)) =
      Charge.variance ν R * (insertPair (box R) evaluation)^[n] (corr ν) q := by
  have he (a b : Site) (f g : Fin n → ↥(box R)) :
      word (q * (evaluation a / evaluation b)) f g * evaluation b / evaluation a =
        word q f g := by
    unfold word
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [sum_pair i j, iterate_eq, Charge.variance_eq_sum hν R, Finset.sum_comm (s := box R)]
  simp only [word_pair, Fin.insertNth_apply_same, he, ← Finset.sum_mul]
  rw [mul_comm]
  simp only [Finset.mul_sum]
  exact sum_subtype (box R) (fun a b =>
    (∑ f : Fin n → ↥(box R), ∑ g : Fin n → ↥(box R), corr ν (word q f g)) *
      twoPoint ν (a-b))

private theorem sum_swap {A B : Type} [Fintype A] [Fintype B] (F : A → A → B → B → ℝ) :
    (∑ f, ∑ g, ∑ i, ∑ j, F f g i j) = ∑ i, ∑ j, ∑ f, ∑ g, F f g i j := by
  simp_rw [← Fintype.sum_prod_type' (fun f g => ∑ i, ∑ j, F f g i j),
    ← Fintype.sum_prod_type' (fun i j => F _ _ i j)]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

theorem power_three_le (hν : IsFreeBoundaryState β ν) (R : ℕ) (E : Finset Site) :
    power ν (box R) E 3 ≤ 9 * Charge.variance ν R * power ν (box R) E 2 := by
  unfold power
  rw [insertPair, insertPair]
  simp only [one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [iterate_eq]
  refine (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ =>
    cross hν x y f g).trans_eq ?_
  rw [sum_swap]
  simp only [cross_sum hν, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem power_one_le_variance (hν : IsFreeBoundaryState β ν) (R : ℕ) (E : Finset Site) :
    power ν (box R) E 1 ≤ 9 * Charge.variance ν R * power ν (box R) E 0 :=
  power_one_le _ _ _ (mul_nonneg (by norm_num) (Charge.variance_pos hν R).le)
    (power_three_le hν R E)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed
end
