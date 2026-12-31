module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Cylinder

/-! The centered test and the sign of the new projection
increment furnish a bounded witness to the first absolute moment.
Only the larger table is used in the resulting finite sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit (source)
open Meet.Reading.Orbit.Insertion (moment Supported)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {q : Letters A} {K : Channel (width m) A} (hk : K.push q = q)
    {S T U J : Finset Site} {B : ℝ}
local notation "Y" => Hilbert.tests q

theorem sign_test {x : regular hk} (hx : Supported U x) :
    ∃ g : (↥U → A) → ℝ, (∀ y, |g y| ≤ 1) ∧
      moment 1 x = ⟪x.val,(Y).expand U g⟫ := by
  let a := fun y => (source hk).average U y x.val
  have he : x = cylinder hk a := by
    apply Subtype.ext
    exact hx.symm.trans ((source hk).localize_apply _ _)
  let g := fun y => if 0 ≤ a y then (1:ℝ) else -1
  refine ⟨g,fun y => by unfold g; split <;> simp,?_⟩
  rw [he,Density.cylinder_one]
  change _ = ⟪(Y).expand U a,(Y).expand U g⟫
  rw [← read_product hk (Subset.refl U) (Subset.refl U)]
  refine sum_congr rfl fun y _ => ?_
  change entries q U y * |a y| = entries q U y * (a y * g y)
  unfold g
  split
  · rw [abs_of_nonneg ‹_›,mul_one]
  rw [abs_of_neg (lt_of_not_ge ‹_›),mul_neg_one]

theorem centered (hs : S ⊆ J) (ht : T ⊆ J) (f : (↥S → A) → ℝ)
    (hf : ∀ y, |f y| ≤ B) :
    ∃ F : (↥J → A) → ℝ, (∀ y, |F y| ≤ 2 * B) ∧
    (∀ g : (↥T → A) → ℝ, ∑ y, entries q J y * (F y * g (project ht y)) = 0) ∧
    (Y).expand J F = (Y).expand S f - (source hk).localize T ((Y).expand S f) := by
  let x := (Y).expand S f
  let a := fun y => (source hk).average T y x
  let F := fun y => f (project hs y) - a (project ht y)
  have he : (Y).expand J F = x - (source hk).localize T x := by
    rw [Sample.localize_apply,Sample.projection]
    change _ = (Y).expand S f - (Y).expand T a
    rw [Tests.expand_refine _ hs,Tests.expand_refine _ ht,Tests.expand_sub]
    rfl
  refine ⟨F,fun y => (abs_sub ..).trans ((add_le_add (hf _) (bounded_average hk hs ht f hf _)).trans_eq (two_mul B).symm),fun g => ?_,he⟩
  have hh := read_product hk (Subset.refl J) ht F g
  rw [he,inner_sub_left,localize_inner hk,(source hk).localize_expand (Subset.refl _),sub_self] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
