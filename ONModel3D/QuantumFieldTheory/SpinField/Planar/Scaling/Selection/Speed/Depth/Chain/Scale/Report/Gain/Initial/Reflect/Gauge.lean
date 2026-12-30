module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract a constant and truncated translation differences.
The change in the two signed sums cancels pointwise on a common ring,
including pairs of arbitrarily small local probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Meet.Reading (project)
open Recovery.Letter (Word)
open Carrier.Feedback (shift_sum shift_boundary)
open scoped Classical

variable {A : Type} {M a m n r R : ℕ} {e : Fin M → Site}
    {f g : ∀ k, Word A k → ℝ}

theorem partialField_sub (f g : ∀ k, Word A k → ℝ) (a : ℕ) (x : Site → A) :
    partialField (f - g) a x = partialField f a x - partialField g a x := by
  simp only [partialField, Pi.sub_apply, sum_sub_distrib]

theorem shift_shift (u i : Site) (x : Site → A) :
    Reference.shift u (Reference.shift i x) = Reference.shift (i+u) x := by
  funext j
  exact congrArg x (add_assoc i u j).symm

variable [Nonempty A]

theorem partialField_local (hm : a + 1 ≤ m) {u : Site} (hu : ‖u‖ ≤ 1)
    (v : ∀ k, Word A k → ℝ) (x : Site → A) :
    partialField v a (Reference.shift u (Carrier.extend ((box m).restrict x))) =
      partialField v a (Reference.shift u x) := by
  refine sum_congr rfl fun k hk => congrArg (v k) ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have h₁ : (1 : ℝ) + k ≤ m := by exact_mod_cast (show 1 + k ≤ m by omega)
  exact slice_shift (inside_move ((add_le_add hu le_rfl).trans h₁)) x

theorem partialField_plain (hm : a + 1 ≤ m) (v : ∀ k, Word A k → ℝ) (x : Site → A) :
    partialField v a (Carrier.extend ((box m).restrict x)) = partialField v a x := by
  have he (y : Site → A) : Reference.shift 0 y = y := funext fun j => congrArg y (zero_add j)
  simpa only [he] using partialField_local hm (u := 0) (by simp) v x

/-- The local signed statistic before any symmetry average. -/
def scored (v : ∀ k, Word A k → ℝ) (a m : ℕ) (c : ℝ) (e : Fin M → Site)
    (b : Fin M → ∀ k, Word A k → ℝ) (x : Word A m) : ℝ :=
  partialField v a (Carrier.extend x) - c -
    ∑ j, (partialField (b j) a (Reference.shift (e j) (Carrier.extend x)) -
      partialField (b j) a (Carrier.extend x))

theorem scored_restrict (hm : a + 1 ≤ m) (he : ∀ j, ‖e j‖ ≤ 1)
    (v : ∀ k, Word A k → ℝ) (c : ℝ) (b : Fin M → ∀ k, Word A k → ℝ) (x : Site → A) :
    scored v a m c e b ((box m).restrict x) = partialField v a x - c -
      ∑ j, (partialField (b j) a (Reference.shift (e j) x) - partialField (b j) a x) := by
  rw [scored, partialField_plain hm]
  exact congrArg (_ - ·) (sum_congr rfl fun j _ => by
    rw [partialField_local hm (he j), partialField_plain hm])

private theorem shifted_sum (v : ∀ k, Word A k → ℝ) {u : Site} (hu : ‖u‖ ≤ 1)
    {x z : Word A R} (hr : project (S := box R \ box r) sdiff_subset x = project sdiff_subset z)
    (hn : r + a + 1 ≤ n) :
    let F (y : Word A R) (i : Site) := partialField v a (Reference.shift i (Carrier.extend y))
    ∑ i ∈ box n, (F x (i+u) - F x i) = ∑ i ∈ box n, (F z (i+u) - F z i) := by
  intro F
  let H (i : Site) := F x i - F z i
  have hz (i : Site) (hi : (n : ℝ) < ‖i‖ + 1) : |H i| ≤ 0 := by
    have he : F x i = F z i := by
      refine sum_congr rfl fun k hk => congrArg (v k) ?_
      apply slice_equal hr
      intro hm
      have ht : (↑(r+k) : ℝ) + 1 ≤ n := by
        exact_mod_cast (show r + k + 1 ≤ n from by have := mem_range.mp hk; omega)
      exact hi.not_ge ((add_le_add (Critical.mem_box_norm.mp hm) le_rfl).trans ht)
    simp only [H, he, sub_self, abs_zero, le_refl]
  have h₀ := shift_sum (box n) u H
    (fun i hi hi' => hz i (shift_boundary hu (.inl ⟨hi, hi'⟩)).1)
    (fun i hi hi' => hz i (shift_boundary hu (.inr ⟨hi, hi'⟩)).1) le_rfl
  rw [mul_zero] at h₀
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (abs_nonpos_iff.mp h₀)
  exact sum_congr rfl fun i _ => by unfold H; ring

theorem scored_difference (hm : a + 1 ≤ m) (he : ∀ j, ‖e j‖ ≤ 1)
    (v : ∀ k, Word A k → ℝ) (c : ℝ) (b : Fin M → ∀ k, Word A k → ℝ)
    {x z : Word A R} (hr : project (S := box R \ box r) sdiff_subset x = project sdiff_subset z)
    (hn : r + a + 1 ≤ n) :
    signedSum (scored v a m c e b) n x - signedSum (scored v a m c e b) n z =
      windowField v a n x - windowField v a n z := by
  let H (y : Word A R) (j : Fin M) (i : Site) :=
    partialField (b j) a (Reference.shift i (Carrier.extend y))
  have ht (y : Word A R) : signedSum (scored v a m c e b) n y =
      windowField v a n y - (∑ _i ∈ box n, c) -
        ∑ j, ∑ i ∈ box n, (H y j (i+e j) - H y j i) := by
    simp only [signedSum, slice, scored_restrict hm he, shift_shift]
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
    rfl
  have hshift (j : Fin M) : ∑ i ∈ box n, (H x j (i+e j) - H x j i) =
      ∑ i ∈ box n, (H z j (i+e j) - H z j i) := shifted_sum (b j) (he j) hr hn
  rw [ht, ht, sum_congr rfl (fun j _ => hshift j)]
  ring

variable [Fintype A] [MeasurableSpace A] {p q : Letters A} {D θ η E : ℝ}

theorem Signed.scored (h : Signed p q m r n R D θ
    (fun x => windowField f a n x - windowField g a n x) η E)
    (hm : a + 1 ≤ m) (hn : r + a + 1 ≤ n) (he : ∀ j, ‖e j‖ ≤ 1)
    (c : ℝ) (b : Fin M → ∀ k, Word A k → ℝ) :
    Signed p q m r n R D θ (signedSum (Reflect.scored (f - g) a m c e b) n) η E := by
  apply h.replace
  intro x z hx
  rw [scored_difference hm he _ _ _ hx hn]
  simp only [windowField, partialField_sub, sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
