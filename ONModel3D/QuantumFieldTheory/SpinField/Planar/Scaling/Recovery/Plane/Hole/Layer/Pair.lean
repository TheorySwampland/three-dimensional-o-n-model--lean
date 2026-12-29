module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Frame

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (clock inclusion placement read read_inner vacuumPhysical)
open scoped ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t U atTop) {ι : Type} [DecidableEq ι] (Y Z : ι → Region)

/-- It suffices to know the two columns of the product against the
physical sector, with arbitrary vectors in that sector as left endpoints. -/
theorem both_of_matrix [Finite ι] {j : ι} {S : Finset ι}
    (hd : ∀ᶠ i in U, separated Y Z i)
    (hf : ∀ k, Light.Plane.Framed V t (patch (Y k) (Z k)))
    (η : Light.Plane.physical hν hv ht)
    (hm : ∀ x y : Light.Plane.physical hν hv ht, y = vacuumPhysical hν hv ht ∨ y = η →
      ⟪x.val,(clock hν t).compress V (joint Y Z (insert j S)) y.val⟫ =
        ⟪x.val,(clock hν t).compress V (localOp Y Z j)
          ((clock hν t).compress V (joint Y Z S) y.val)⟫) :
    both hν hv ht Y Z η j S := by
  have h (y : Light.Plane.physical hν hv ht) (hy : y = vacuumPhysical hν hv ht ∨ y = η) :
      column hν hv ht Y Z j S y :=
    column_of_matrix hν hv ht Y Z j S y (framed Y Z hf S)
      (joint_on Y Z hv hd S) (fun x => hm x y hy)
  exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩

theorem both_of_local [Finite ι] {j : ι} {S : Finset ι} (hj : j ∉ S)
    (hd : ∀ᶠ i in U, separated Y Z i)
    (hf : ∀ k, Light.Plane.Framed V t (patch (Y k) (Z k)))
    (η : Light.Plane.physical hν hv ht)
    (hl : (clock hν t).Local V (localOp Y Z j) (joint Y Z S)) :
    both hν hv ht Y Z η j S := by
  apply both_of_matrix hν hv ht Y Z hd hf η
  intro x y _
  rw [(clock hν t).compress_product V hl (.of_forall (joint_insert Y Z hj))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
