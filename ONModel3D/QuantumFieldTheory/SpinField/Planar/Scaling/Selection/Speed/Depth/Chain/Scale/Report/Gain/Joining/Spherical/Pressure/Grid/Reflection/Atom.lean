module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Correction

/-! Reflect both ordinary and scalar atoms. Scalar corrections include all
subsets of a marked set, with the original signs and multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open scoped Classical

variable {X : Type} {G : Gas X} {f : X → X} {s t : Finset X}
variable [DecidableEq X]

def atom (f : X → X) : Atom X → Atom X :=
  Sum.map f (fun t => t.image f)

namespace Preserves

variable (h : Preserves G f)
include h

theorem atom_twice : Function.Involutive (atom f) := by
  rintro (i|u)
  · exact congrArg Sum.inl (h.twice i)
  exact congrArg Sum.inr (h.double u)

theorem on_atoms {i : Atom X} (hi : i ∈ atoms G s) : atom f i ∈ atoms G (s.image f) := by
  rcases i with i|u
  · exact inl_mem_disjSum.mpr (mem_image_of_mem _ (inl_mem_disjSum.mp hi))
  exact inr_mem_disjSum.mpr (h.piece (inr_mem_disjSum.mp hi))

omit h in
theorem toLeft (u : Finset (Atom X)) : (u.image (atom f)).toLeft = u.toLeft.image f := by
  ext i
  rw [mem_toLeft]
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := mem_image.mp hi
    cases j with
    | inl j => exact mem_image.mpr ⟨j,mem_toLeft.mpr hj,Sum.inl.inj he⟩
    | inr j => cases he
  intro hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨_,mem_toLeft.mp hj,rfl⟩

theorem admissible {u : Finset (Atom X)} (hu : admitted G s u) :
    admitted G (s.image f) (u.image (atom f)) := by
  rw [admitted,Preserves.toLeft]
  refine ⟨h.family hu.1,?_⟩
  intro t ht
  obtain ⟨j,hj,he⟩ := mem_image.mp (mem_toRight.mp ht)
  cases j with
  | inl x => cases he
  | inr v =>
    rw [← Sum.inr.inj he]
    exact h.marked (hu.2 (mem_toRight.mpr hj))

theorem partition {a b : X → ℝ} (he : ∀ i, b (f i) = a i) (s : Finset X) :
    G.partition b (s.image f) = G.partition a s := by
  rw [Gas.partition,Gas.partition,h.families,sum_image h.bundles.twice.injective.injOn]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_image h.twice.injective.injOn]
  exact prod_congr rfl fun i _ => he i

theorem adjustment {a b : X → ℝ} (he : ∀ i, b (f i) = a i) (s : Finset X) :
    Cost.adjustment G b (s.image f) = Cost.adjustment G a s := by
  unfold Cost.adjustment Gas.difference Gas.pressure
  rw [powerset_image,sum_image h.bundles.twice.injective.injOn]
  simp only [card_image_of_injective _ h.twice.injective,h.partition he]

end Preserves

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
