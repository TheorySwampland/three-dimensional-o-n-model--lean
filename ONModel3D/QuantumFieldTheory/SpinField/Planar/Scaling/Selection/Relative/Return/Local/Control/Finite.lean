module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra.Moment
import Mathlib.Data.Finsupp.WellFounded

/-! Each finite coefficient of the normalized insertion is controlled
by one weighted moment of the tested vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open MeasureTheory Finset
open LocalTest (regular regular_moment Density finite_step times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

private theorem moment_sum {I : Type*} {p : ℕ} (hp : 1 ≤ p)
    (J : Finset I) (f : I → regular hk) :
    Insertion.moment p (∑ i ∈ J, f i) ≤ ∑ i ∈ J, Insertion.moment p (f i) := by
  induction J using Finset.induction_on with
  | empty => simp only [sum_empty, Insertion.moment_zero, le_rfl]
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact (Insertion.moment_add hp _ _).trans (add_le_add le_rfl ih)

private theorem moment_sub {p : ℕ} (hp : 1 ≤ p) (f g : regular hk) :
    Insertion.moment p (f - g) ≤ Insertion.moment p f + Insertion.moment p g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  refine (Insertion.moment_add hp _ _).trans_eq ?_
  rw [Insertion.moment_smul, norm_neg, norm_one, one_mul]

private theorem bound_moment {p : ℕ} (hp : 2 ≤ p) :
    Bound (fun x : regular hk => Insertion.moment p x) :=
  ⟨0, p, hp, 1, zero_le_one, fun x => (Center.Test.lp_le hp x).trans_eq (one_mul _).symm⟩

private theorem bound_times {p : ℕ} (g : regular hk) {f : regular hk → regular hk}
    (h : Bound (fun x => Insertion.moment (2 * p) (f x))) :
    Bound (fun x => Insertion.moment p (times g (f x))) :=
  (h.smul (Insertion.moment_nonneg _ _)).mono fun x => Insertion.moment_product p g (f x)

theorem finite_moment {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    (w : Density ι e) (S : Finset Site) (d : ι →₀ ℕ) :
    ∀ p : ℕ, 2 ≤ p → Bound (fun x : regular hk => Insertion.moment p (Insertion.read w S x d)) := by
  let : WellFoundedLT (ι →₀ ℕ) := Finsupp.wellFoundedLT_of_finite
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro p hp
    have hp' : 2 ≤ 2 * p := by omega
    have hp₁ : 1 ≤ p := by omega
    let f (x : regular hk) := finite_step e S (times (w.entry d) x)
    let g (r : (ι →₀ ℕ) × (ι →₀ ℕ)) (x : regular hk) :=
      times (finite_step e S (w.entry r.1)) (Insertion.read w S x r.2)
    have hf : Bound (fun x => Insertion.moment p (f x)) :=
      (bound_times (w.entry d) (bound_moment hp')).mono
        fun x => Insertion.moment_step e S p (times (w.entry d) x)
    have hg : Bound (fun x => ∑ r ∈ Insertion.earlier d, Insertion.moment p (g r x)) :=
      Bound.sum fun r hr => bound_times (finite_step e S (w.entry r.1))
        (ih r.2 (Insertion.earlier_mem hr).2 (2 * p) hp')
    have hsum : Bound (fun x => Insertion.moment p (∑ r ∈ Insertion.earlier d, g r x)) :=
      hg.mono fun x => moment_sum hp₁ _ (fun r => g r x)
    refine (hf.add hsum).mono fun x => ?_
    rw [Insertion.recursion w S x d]
    exact moment_sub hp₁ (f x) (∑ r ∈ Insertion.earlier d, g r x)

theorem finite {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    (w : Density ι e) (S : Finset Site) (d : ι →₀ ℕ) :
    Bound (fun x : regular hk => ‖(Insertion.read w S x d).val‖) :=
  (finite_moment w S d 2 le_rfl).mono fun x => two_le le_rfl (regular_moment (Insertion.read w S x d) 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control
end
