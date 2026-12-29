module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation

/-! # The uniform law of a finite angular word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open StatisticalMechanics PhaseDiagram
open Equator.Plane (digit coordinate)
open Equator.Plane.Angle (turn step)
open MeasureTheory Filter
open scoped Topology


abbrev Bits (n : ℕ) := Fin n → Bool

def read (n : ℕ) (x : Spin 2) (i : Fin n) := digit i.val x

theorem read_measurable (n : ℕ) : Measurable (read n) :=
  Measurable.of_eval fun i => Equator.Plane.measurable_digit i.val

variable {n : ℕ}

private theorem one_change (u v : Bits n) (i : Fin n)
    (h : ∀ j ≠ i, u j = v j) :
    sphereLaw 2 (read n ⁻¹' {u}) ≤ sphereLaw 2 (read n ⁻¹' {v}) := by
  by_cases hi : u i = v i
  · have he : u = v := funext fun j => by
      by_cases hj : j = i
      · subst j
        exact hi
      exact h j hj
    exact le_of_eq (by rw [he])
  have hu : ∃ t, ∀ x, digit i.val x = u i →
      digit i.val (turn t x) = v i ∧ ∀ j ≠ i.val, digit j (turn t x) = digit j x := by
    have hv : v i = !(u i) := by cases hui : u i <;> cases hvi : v i <;> simp_all
    rw [hv]
    cases u i
    · exact ⟨_,fun _ => Equator.Plane.Angle.raise⟩
    · exact ⟨_,fun _ => Equator.Plane.Angle.lower⟩
  obtain ⟨t,ht⟩ := hu
  have hm : MeasurableSet (read n ⁻¹' {v}) := read_measurable n (measurableSet_singleton v)
  rw [← (Equator.Plane.Angle.preserved t).measure_preimage hm.nullMeasurableSet]
  apply measure_mono
  intro x hx
  change read n x = u at hx
  change read n (turn t x) = v
  obtain ⟨hi',hj'⟩ := ht x (congrFun hx i)
  funext j
  by_cases hj : j = i
  · subst j
    exact hi'
  exact (hj' j.val (Fin.val_injective.ne hj)).trans ((congrFun hx j).trans (h j hj))

private theorem compare (u v : Bits n) :
    sphereLaw 2 (read n ⁻¹' {u}) ≤ sphereLaw 2 (read n ⁻¹' {v}) := by
  let change (s : Finset (Fin n)) : Bits n := fun j => if j ∈ s then v j else u j
  have hh (s : Finset (Fin n)) :
      sphereLaw 2 (read n ⁻¹' {u}) ≤ sphereLaw 2 (read n ⁻¹' {change s}) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : change ∅ = u := funext fun j => by simp [change]
      rw [he]
    | insert i s _ ih =>
      exact ih.trans (one_change _ _ i fun j hj => by simp [change,hj])
  have he : change Finset.univ = v := funext fun j => by simp [change]
  simpa only [he] using hh Finset.univ

/-- Every length n word has the same probability under the single-site law. -/
theorem read_mass (u : Bits n) :
    (sphereLaw 2).real (read n ⁻¹' {u}) = (Fintype.card (Bits n) : ℝ)⁻¹ := by
  have hu : ∀ v : Bits n, (sphereLaw 2).real (read n ⁻¹' {v}) =
      (sphereLaw 2).real (read n ⁻¹' {u}) := by
    intro v
    exact congrArg ENNReal.toReal (le_antisymm (compare v u) (compare u v))
  have hs := sum_measureReal_preimage_singleton (μ := sphereLaw 2)
    (f := read n) Finset.univ (fun v _ => read_measurable n (measurableSet_singleton v))
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.coe_univ, Set.preimage_univ, probReal_univ] at hs
  exact eq_inv_of_mul_eq_one_right hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
