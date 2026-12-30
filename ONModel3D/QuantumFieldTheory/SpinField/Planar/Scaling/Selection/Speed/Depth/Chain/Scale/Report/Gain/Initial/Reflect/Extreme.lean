module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Twin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sum the signed contrast over a tested event. For an extreme
likelihood on a local word it suffices to pay the small marginal
under the opposite law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Real (log exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p q : Letters A} {m R : ℕ} {θ u : ℝ} {Γ U : Set (Word A R)} {s : Bool}

theorem both_nonneg (p q : Letters A) (U : Set (Word A R)) : 0 ≤ both p q (box R) U :=
  add_nonneg (chance_nonneg _ _) (chance_nonneg _ _)

private theorem sum_orient {X : Type*} (J : Finset X) (s : Bool) (p q : X → ℝ) :
    ∑ x ∈ J, orient s (p x - q x) ≤ |(∑ x ∈ J, p x) - ∑ x ∈ J, q x| := by
  cases s
  · simp only [orient, Bool.false_eq_true, ite_false, sum_neg_distrib, sum_sub_distrib]
    exact neg_le_abs _
  simp only [orient, ite_true, sum_sub_distrib]
  exact le_abs_self _

theorem signed_cost (hu : u ≤ 1)
    (h : ∀ x ∈ Γ, x ∉ U → u/3 * (entries p (box R) x + entries q (box R) x) ≤
      orient s (entries p (box R) x - entries q (box R) x)) :
    u/3 * both p q (box R) Γ ≤ |chance p (box R) Γ - chance q (box R) Γ| +
      2 * both p q (box R) U := by
  let P := entries p (box R)
  let Q := entries q (box R)
  let J := univ.filter (· ∈ Γ)
  have he (x : Word A R) (hx : x ∈ J) :
      u/3 * (P x + Q x) ≤ orient s (P x - Q x) + 2 * (if x ∈ U then P x + Q x else 0) := by
    by_cases hx' : x ∈ U
    · rw [ite_eq_left hx']
      have hp : 0 ≤ P x := measureReal_nonneg
      have hq : 0 ≤ Q x := measureReal_nonneg
      have hh := mul_le_mul_of_nonneg_right hu (add_nonneg hp hq)
      cases s <;> simp only [orient, Bool.false_eq_true, ite_false, ite_true] <;>
        linarith only [hh,hp,hq]
    rw [ite_eq_right hx', mul_zero, add_zero]
    exact h x (mem_filter.mp hx).2 hx'
  rw [both_eq, mul_sum, both_eq]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter]
  refine add_le_add (sum_orient J s P Q) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
    fun _ _ _ => add_nonneg measureReal_nonneg measureReal_nonneg

variable [MeasurableSingletonClass A] [Nonempty A] {z : Site}

theorem chance_slice (hP : Homogeneous p) (hz : StatisticalMechanics.move z (box m) ⊆ box R)
    (U : Set (Word A m)) :
    chance p (box R) {x | slice z m x ∈ U} = chance p (box m) U := by
  let J := univ.filter fun x : Word A R => slice z m x ∈ U
  have hs := sum_fiberwise_of_maps_to (s := J) (t := univ.filter (· ∈ U)) (g := slice z m)
    (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) (entries p (box R))
  refine hs.symm.trans (sum_congr rfl fun y hy => ?_)
  refine Eq.trans ?_ (slice_mass hP hz y)
  unfold J
  rw [filter_filter]
  refine sum_congr (filter_congr fun x _ => ⟨And.right, fun hx => ⟨?_,hx⟩⟩) fun _ _ => rfl
  rw [hx]
  exact (mem_filter.mp hy).2

theorem small_side (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hz : StatisticalMechanics.move z (box m) ⊆ box R)
    (h : ∀ x ∈ Γ, θ < logAt p q m x z) :
    chance q (box R) Γ ≤ exp (-θ) := by
  let U := {y | θ < log (entries p (box m) y / entries q (box m) y)}
  refine (chance_mono q (show Γ ⊆ {x | slice z m x ∈ U} from h)).trans ?_
  rw [chance_slice hQ hz]
  have he : chance q (box m) U ≤ exp (-θ) * ∑ y, entries p (box m) y := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (· ∈ U) univ)
      (fun _ _ _ => mul_nonneg (Real.exp_pos _).le measureReal_nonneg))
    refine sum_le_sum fun y hy => ?_
    have hratio : θ < log (entries p (box m) y / entries q (box m) y) := (mem_filter.mp hy).2
    rw [← div_le_iff₀ (hp _ _), ← Real.log_le_iff_le_exp (div_pos (hq _ _) (hp _ _)),
      ← inv_div, Real.log_inv]
    exact neg_le_neg hratio.le
  rwa [Meet.Reading.total, mul_one] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
