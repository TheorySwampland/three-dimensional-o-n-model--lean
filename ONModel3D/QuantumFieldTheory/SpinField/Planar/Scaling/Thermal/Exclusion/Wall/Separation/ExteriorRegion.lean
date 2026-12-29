module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.MovingExposure

/-! An angular subrecord in the exterior of a moving box can project
weakly onto the complete magnetic record there. Its spin support can
be unbounded, disconnected or have no lattice thickness. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Strong Recovery.Block

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {V : Set (Point 2)}
  {B C : ι → Set Site} {A : ℕ → Set Site} {E : Set (Point 2)}
open Block.Unit (Moving Rectangular)

theorem Exposure.moving (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j l atTop) (ha : Moving E (Window.mesh h) A) (hv : E ⊆ V) :
    Exposure h l j (fun i => A (j i)) V := by
  have he : Pairwise fun _ _ : Unit => Disjoint (closure E) (closure E) :=
    fun _ _ h' => False.elim (h' (Subsingleton.elim ..))
  simpa only [Set.iUnion_const] using Exposure.family (E := fun _ : Unit => E)
    (A := fun n _ => A n) h hν hS hQ hj (fun _ => ha) he
    (show (⋃ _ : Unit, E) ⊆ V by simpa only [Set.iUnion_const])

theorem Regional.subset (hr : Regional h l j C V) (hb : ∀ᶠ i in l, B i ⊆ C i) :
    Regional h l j B V :=
  fun Y hy hd _ hp => hr Y hy ((hd.and hb).mono fun _ hi => hi.1.mono hi.2) _ hp

theorem Regional.rectangle [l.NeBot] (h : Realizes ν S p u Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j l atTop)
    (hv : Rectangular V)
    (hb : ∀ᶠ i in l, B i ⊆ location (Window.mesh h (j i)) ⁻¹' V) :
    Regional h l j B V :=
  ((Exposure.moving h hν hS hQ hj
    (hv.moving (vanishing_reciprocal h.strict h.pos)) Set.Subset.rfl).regional
    hν hS hj).subset hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
