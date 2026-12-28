module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Blocks
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Choose a separated subfamily uniformly, independently of the
uniform draws inside the blocks. The one-block edit gives an exponential
bound for missing a fixed word. This version does not require conditioning
on an order of the visited cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset Stress.Fixed.Gap.Screen.Blocks

namespace Selection

variable {I : Type} [DecidableEq I] {G A : Finset I}
    {N : I → Finset I} {K : ℕ} {p : I → ℝ}

/-- Miss probability for a fixed family, restricted to the tests in A. -/
def score (p : I → ℝ) (A S : Finset I) :=
  ∏ i ∈ A, if i ∈ S then 1 - p i else 1

theorem score_nonneg (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (A S : Finset I) :
    0 ≤ score p A S :=
  prod_nonneg fun i _ => ite_nonneg (sub_nonneg.mpr (hp i).2) zero_le_one

private theorem edit_le (N : I → Finset I) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {j : I} (hj : j ∉ A) (S : Finset I) :
    score p A S ≤ score p A (edit N j S) := by
  apply prod_le_prod₀ (fun i _ => ite_nonneg (sub_nonneg.mpr (hp i).2) zero_le_one)
  intro i hi
  by_cases he : i ∈ edit N j S
  · have h : i ∈ S :=
      (mem_sdiff.mp ((mem_insert.mp he).resolve_left (fun h => hj (h ▸ hi)))).1
    rw [ite_eq_left he, ite_eq_left h]
  rw [ite_eq_right he]
  split
  · exact sub_le_self _ (hp i).1
  · exact le_rfl

private theorem active (hn : ∀ i, i ∈ N i) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hk : ∀ i, (N i).card ≤ K) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {j : I} (hj : j ∉ A) (hg : j ∈ G) :
    (∑ S ∈ family G N, score p A S) / (2:ℝ)^K ≤
      ∑ S ∈ family G N, if j ∈ S then score p A S else 0 := by
  let F (S : Finset I) := if j ∈ S then score p A S else 0
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^K), mul_comm]
  refine le_trans ?_ (sum_edit hg (hn _) hs (hk _) F
    (fun S => ite_nonneg (score_nonneg hp _ S) le_rfl))
  refine sum_le_sum fun S _ => ?_
  rw [show F (edit N j S) = score p A (edit N j S) from
    ite_eq_left (mem_insert_self _ _)]
  exact edit_le N hp hj S

private theorem insert_le (hn : ∀ i, i ∈ N i) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hk : ∀ i, (N i).card ≤ K) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {j : I} (hj : j ∉ A) (hg : j ∈ G) :
    (∑ S ∈ family G N, score p (insert j A) S) ≤
      Real.exp (-(p j / (2:ℝ)^K)) * ∑ S ∈ family G N, score p A S := by
  have he (S) : score p (insert j A) S = score p A S -
      p j * (if j ∈ S then score p A S else 0) := by
    rw [score,prod_insert hj]
    change (if j ∈ S then 1 - p j else 1) * score p A S = _
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum]
  let v := ∑ S ∈ family G N, score p A S
  calc
    _ ≤ v - p j * (v / (2:ℝ)^K) := sub_le_sub_left
      (mul_le_mul_of_nonneg_left (active hn hs hk hp hj hg) (hp j).1) _
    _ = (-(p j / (2:ℝ)^K) + 1) * v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
      (sum_nonneg fun _ _ => score_nonneg hp _ _)

theorem miss (hn : ∀ i, i ∈ N i) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hk : ∀ i, (N i).card ≤ K) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ha : A ⊆ G) :
    (∑ S ∈ family G N, score p A S) ≤
      Real.exp (-((∑ i ∈ A, p i) / (2:ℝ)^K)) * (family G N).card := by
  induction A using Finset.induction_on with
  | empty => simp [score]
  | @insert j A hj ih =>
    obtain ⟨hg,ha⟩ := insert_subset_iff.mp ha
    refine (insert_le hn hs hk hp hj hg).trans ?_
    rw [sum_insert hj, add_div, neg_add, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih ha) (Real.exp_pos _).le

end Selection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
