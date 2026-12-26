module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Definition

/-! A sampled zone contributes a finite dose of one sign whenever its
shape is nonnegative on the sampled sites. Sites at which the shape
vanishes make no contribution to a marked insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose Legs)

variable (D : Zone) (z : UnitFn)

theorem dose_apply (n : ℕ) (t : ℝ) (i : Site) :
    D.dose z n t i = if i ∈ D.sites n then
      t * spinUnit z n ^ 2 * D.shape (point n i) / (D.sites n).card else 0 := by
  simp only [dose, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

theorem dose_support_subset (n : ℕ) (t : ℝ) : (D.dose z n t).support ⊆ D.sites n := by
  intro i hi
  by_contra hn
  exact Finsupp.mem_support_iff.mp hi ((D.dose_apply z n t i).trans (ite_eq_right hn))

theorem dose_neg (n : ℕ) (t : ℝ) : D.dose z n (-t) = -D.dose z n t := by
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.neg_apply, dose_apply, dose_apply]
  split <;> simp [neg_div]

variable {n : ℕ} {t : ℝ}

theorem dose_nonneg_of (hd : ∀ i ∈ D.sites n, 0 ≤ D.shape (point n i)) (ht : 0 ≤ t) :
    0 ≤ D.dose z n t := by
  intro i
  rw [Finsupp.zero_apply, dose_apply]
  split
  · rename_i hi
    exact div_nonneg (mul_nonneg (mul_nonneg ht (sq_nonneg _)) (hd i hi)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem abs_dose (t : ℝ) (hd : ∀ i ∈ D.sites n, 0 ≤ D.shape (point n i)) :
    |D.dose z n t| = D.dose z n |t| := by
  refine Finsupp.ext fun i => ?_
  change |D.dose z n t i| = D.dose z n |t| i
  rw [dose_apply, dose_apply]
  split
  · rename_i hi
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (spinUnit z n)), abs_of_nonneg (hd i hi),
      Nat.abs_cast]
  · exact abs_zero

theorem dose_signed (t : ℝ) (hd : ∀ i ∈ D.sites n, 0 ≤ D.shape (point n i)) :
    0 ≤ D.dose z n t ∨ D.dose z n t ≤ 0 := by
  rcases le_total 0 t with ht | ht
  · exact .inl (D.dose_nonneg_of z hd ht)
  have h := D.dose_nonneg_of z hd (neg_nonneg.mpr ht)
  rw [dose_neg] at h
  exact .inr (neg_nonneg.mp h)

theorem sum_dose (n : ℕ) (t : ℝ) (F : Site → ℝ) :
    (∑ i ∈ (D.dose z n t).support, D.dose z n t i * F i) =
      t * spinUnit z n ^ 2 * D.sum n F := by
  refine (Finsupp.sum_of_support_subset (D.dose z n t) (D.dose_support_subset z n t)
    (fun i a => a * F i) (fun _ _ => zero_mul _)).trans ?_
  change _ = t * spinUnit z n ^ 2 *
    ((∑ i ∈ D.sites n, D.shape (point n i) * F i) / (D.sites n).card)
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dose_apply, ite_eq_left hi]
  ring

/-- Removing one layer is the sum of the old reading and one
site average with the two orientations of a vertical insertion. -/
theorem advance_eq {K : Type} (ν : State) (f : K → Dose) (s : Finset K) (j : K) (P N : Legs)
    {z : UnitFn} (h : f j = D.dose z n t) :
    Replica.Layer.advance ν f s j P N = Replica.Layer.read ν f s P N +
      t * spinUnit z n ^ 2 * D.sum n (fun i => ∑ l : Bool,
        Replica.Layer.read ν f s ((l,i)::P) ((!l,i)::N)) := by
  rw [Replica.Layer.advance_eq, h, sum_dose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
