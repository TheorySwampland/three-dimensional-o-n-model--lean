module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Flux
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Facing.Equivariance

/-! The oriented observation of a periodic sample uses one independent Haar frame for both layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ}

open Character (haar)
open Restriction (H)
open Affinity (U half)
open Periodic (T)
variable {n : ℕ} [NeZero n]

/-- From a pair of layers and a stabilizer frame to the pair in the appointed direction. -/
def orient (p : (Layer N L × Layer N L) × H N) :=
  Facing.pair ((p.1.1, p.2), p.1.2)

theorem reorder {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (X × X) × Y => ((p.1.1,p.2),p.1.2))
      ((μ.prod μ).prod ν) ((μ.prod ν).prod μ) :=
  ((measurePreserving_prodAssoc μ ν μ).symm _).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ μ ν))

theorem preserving (N L : ℕ+) (β : ℝ) :
    MeasurePreserving orient ((Facing.independent N L β).prod (haar (H N)))
      (Facing.reference N L β) :=
  (Facing.pair_preserving N L β).comp (reorder (Stationary.law N L β) _)

theorem U_orient (β : ℝ) (r : ℕ) (p : (Layer N L × Layer N L) × H N) :
    U N L β r (orient p) = U N L β r p.1 :=
  Affinity.U_turn β r (Facing.rotation (p.1.1,p.2)) p.1.1 p.1.2

theorem integrate (β : ℝ) (r R : ℕ) {F : Layer N L × Layer N L → ℝ} (hF : Measurable F) :
    (∫ z, F z * (U N L β r z * U N L β R z) ∂Facing.reference N L β) =
      ∫ p, F (orient p) * (U N L β r p.1 * U N L β R p.1)
        ∂(Facing.independent N L β).prod (haar (H N)) := by
  have hm : Measurable fun z => F z * (U N L β r z * U N L β R z) :=
    hF.mul ((U _ _ _ _).continuous.measurable.mul (U _ _ _ _).continuous.measurable)
  have h := preserving N L β
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [U_orient]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end
