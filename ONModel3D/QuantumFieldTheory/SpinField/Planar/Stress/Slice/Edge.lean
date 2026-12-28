module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Vertex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Weighted

/-!
# A common majorant for the magnetic word at a fixed physical split

The constant is uniform over the integer width, the spin labels and all
positions of the center and spectators. Dependence on the physical
displacement is retained through the edge between the two prescribed legs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}

/-- The physical coordinates need to be distinct only after splitting.
No separation or non-coincidence of the sampled sites is required. -/
theorem magneticPair_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p)
    (t : Spacing) (j : Fin 3) (s : Bool) (n : ℕ) :
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ+ in atTop,
      ∀ (l : Fin n → Fin 2) (i : Fin 2) (Y : Config 2 (n+1)),
        Function.Injective (Fin.cons (Y 0 + v) (Fin.cons (Y 0 - v) (Fin.tail Y))) →
        |magneticPair ν z t R l j s i (translationSite (ratioMesh t R).val ∘ Y)| ≤
          C * ∏ k, twoVertex p v (Y 0) (Fin.tail Y) k := by
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  obtain ⟨C, hC, he⟩ := spinMoment_weighted hν hS h hp (n+2)
  have ha : Tendsto (ratioMesh t) atTop atBot :=
    tendsto_atBot.mpr fun b => ((ratioMesh_vanishing t).eventually_lt_const b.property).mono
      fun _ hb => hb.le
  refine ⟨C * (1 + ‖v + v‖ ^ (-p)), by positivity, ?_⟩
  filter_upwards [ha.eventually he] with R hR l i Y hy
  have hb := hR (Fin.cons i (Fin.cons i l)) (Insertion.pairConfig v (Y 0, Fin.tail Y)) hy
    (Slice.charge p v (Y 0) (Fin.tail Y))
    (Slice.one_le_charge p v _ _) (Slice.edge p v _ _)
  rw [Slice.prod_charge, ← mul_assoc] at hb
  rw [magneticPair, splitSites_translate]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
