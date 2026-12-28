module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Coordinate

/-! Two arrays of independent coordinates, sampled independently.
Every score can use its own finite subset in each of the arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open ProbabilityTheory
open scoped ENNReal Classical

variable {I J K X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Inhabited X] [Inhabited Y] {μ : Measure (I → X)} {ν : Measure (J → Y)}

theorem independent_pair
    (hμ : iIndepFun (fun i : I => fun x : I → X => x i) μ)
    (hν : iIndepFun (fun j : J => fun y : J → Y => y j) ν)
    (A : K → Finset I) (B : K → Finset J)
    (ha : Pairwise (fun v w => Disjoint (A v) (A w)))
    (hb : Pairwise (fun v w => Disjoint (B v) (B w)))
    {f : K → (I → X) × (J → Y) → ℝ} (hf : ∀ v, Measurable (f v))
    (hl : ∀ v (x y : (I → X) × (J → Y)), (∀ i ∈ A v, x.1 i = y.1 i) → (∀ j ∈ B v, x.2 j = y.2 j) →
      f v x = f v y) : iIndepFun f (μ.prod ν) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  let g (v : K) (x : I → X) := if v ∈ s then ν (Prod.mk x ⁻¹' (f v ⁻¹' sets v)) else 0
  have hg (v : K) : Measurable (g v) := by
    by_cases hv : v ∈ s
    · simp only [g,ite_eq_left hv]
      exact measurable_measure_prodMk_left ((hf v) (hs v hv))
    simp only [g,ite_eq_right hv]
    exact measurable_const
  have hi : iIndepFun g μ := by
    refine independent_coordinates hμ A ha hg ?_
    intro v x y hx
    by_cases hv : v ∈ s
    · simp only [g,ite_eq_left hv]
      apply congrArg ν
      ext z
      simp only [Set.mem_preimage,hl v (x,z) (y,z) hx (fun _ _ => rfl)]
    simp only [g,ite_eq_right hv]
  have hj (x : I → X) : iIndepFun (fun v y => f v (x,y)) ν :=
    independent_coordinates hν B hb (fun v => (hf v).comp measurable_prodMk_left)
      (fun v y z he => hl v (x,y) (x,z) (fun _ _ => rfl) he)
  have hset : MeasurableSet (⋂ v ∈ s, f v ⁻¹' sets v) :=
    s.measurableSet_biInter fun v hv => (hf v) (hs v hv)
  rw [Measure.prod_apply hset]
  refine Eq.trans ?_ ((lintegral_prod_eq_prod_lintegral_of_indepFun s g hi hg).trans ?_)
  · refine lintegral_congr fun x => ?_
    simp only [Set.preimage_iInter]
    refine ((hj x).measure_inter_preimage_eq_mul s hs).trans ?_
    refine Finset.prod_congr rfl fun v hv => ?_
    unfold g
    rw [ite_eq_left hv]
    rfl
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [Measure.prod_apply ((hf v) (hs v hv))]
  simp only [g,ite_eq_left hv]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
