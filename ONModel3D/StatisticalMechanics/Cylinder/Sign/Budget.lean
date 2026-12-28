module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Mark
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Correlate
import Mathlib.Tactic

/-! A finite perturbation bound for the partition function, including dilated amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Stiffness Function

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

def Budget (A : I → I → ℝ) (c : I → ℝ) (B : ℝ) : Prop :=
  ∀ i, 9 * (∑ j, |A i j|) + 3 * |c i| ≤ B

theorem mass_rescale (A : I → I → ℝ) (c x : I → ℝ) :
    mass A c x =
      Mark.mass (fun i j => 9 * A i j) (fun i => 3 * c i) (fun i => x i / 3) := by
  rw [mass_mark, Mark.mass, Mark.mass, Mark.signSum, Mark.signSum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [one_mul, one_mul]
  refine congrArg Real.exp (congrArg₂ (· + ·) ?_ ?_)
  · refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [Wick.signed]
    ring
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Wick.signed]
  ring

variable {B : ℝ}

theorem Budget.single (h : Budget A c B) (hs : ∀ i j, A i j = A j i)
    {x y : I → ℝ} (hx : 0 ≤ x) (hx' : ∀ i, x i ≤ 3)
    (hy : 0 ≤ y) (hy' : ∀ i, y i ≤ 3) (i : I) (he : ∀ j, j ≠ i → x j = y j) :
    mass A c x ≤ Real.exp B * mass A c y := by
  let A' := fun i j => 9 * A i j
  let c' := fun i => 3 * c i
  let z := fun i => x i / 3
  have hA (i j) : A' i j = A' j i := congrArg (9 * ·) (hs i j)
  have hb (i) : |z i| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ z i from div_nonneg (hx i) (by norm_num))]
    dsimp [z]
    linarith [hx' i]
  have hc : Mark.strain A' c' i ≤ B := by
    simpa only [Mark.strain, A', c', abs_mul, abs_of_pos (show (0:ℝ)<9 by norm_num),
      abs_of_pos (show (0:ℝ)<3 by norm_num), ← Finset.mul_sum] using h i
  have hyz : update z i (y i / 3) = fun j => y j / 3 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    rw [update_of_ne hj, show z j = _ from congrArg (· / 3) (he j hj)]
  have ht := Mark.mass_le_exp (r := c') hA hb i
    (show z i ∈ Set.Icc (0:ℝ) 1 from ⟨div_nonneg (hx i) (by norm_num), (le_abs_self _).trans (hb i)⟩)
    (show y i / 3 ∈ Set.Icc (0:ℝ) 1 from ⟨div_nonneg (hy i) (by norm_num), by linarith [hy' i]⟩)
  rw [update_eq_self, hyz] at ht
  rw [mass_rescale, mass_rescale]
  exact ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (Mark.mass_pos _).le)

theorem Budget.finite (h : Budget A c B) (hs : ∀ i j, A i j = A j i)
    {x y : I → ℝ} (hx : 0 ≤ x) (hx' : ∀ i, x i ≤ 3)
    (hy : 0 ≤ y) (hy' : ∀ i, y i ≤ 3) (S : Finset I) (he : ∀ j, j ∉ S → x j = y j) :
    mass A c x ≤ Real.exp (B * S.card) * mass A c y := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have heq : x = y := funext fun j => he j (Finset.notMem_empty j)
    simp [heq]
  | @insert i S hi ih =>
    let z := update x i (y i)
    have hz : 0 ≤ z := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [z] using hy i
      simpa [z, hj] using hx j
    have hz' : ∀ j, z j ≤ 3 := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [z] using hy' i
      simpa [z, hj] using hx' j
    have h1 := h.single hs hx hx' hz hz' i fun j hj => (update_of_ne hj _ _).symm
    have h2 := ih hz hz' fun j hj => by
      by_cases e : j = i
      · subst j
        simp [z]
      rw [show z j = x j from update_of_ne e _ _, he j (by simp [e, hj])]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    congr 2
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
