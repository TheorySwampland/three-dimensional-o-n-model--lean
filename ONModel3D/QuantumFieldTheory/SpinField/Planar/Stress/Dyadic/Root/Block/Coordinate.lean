module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition

/-! Joint independence of observations supported on disjoint finite
sets of independent coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open ProbabilityTheory
open scoped Classical

variable {I K X Y : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y]
    {μ : Measure (I → X)}

private def extend (A : Finset I) (x : ↥A → X) (i : I) : X :=
  if h : i ∈ A then x ⟨i,h⟩ else default

private theorem measurable_extend (A : Finset I) :
    Measurable (extend (X := X) A) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ A
  · simp only [extend,dite_eq_left hi]
    exact measurable_pi_apply _
  simp only [extend,dite_eq_right hi]
  exact measurable_const

private theorem event (A : Finset I) {s : Set (I → X)} (h : MeasurableSet s)
    (hl : ∀ x y : I → X, (∀ i ∈ A, x i = y i) → (x ∈ s ↔ y ∈ s)) :
    ∃ t : Set (↥A → X), MeasurableSet t ∧ s =
      (fun x : I → X => fun i : ↥A => x i) ⁻¹' t := by
  refine ⟨extend A ⁻¹' s,(measurable_extend A) h,?_⟩
  ext x
  exact hl x (extend A (fun i => x i)) (fun i hi => by simp only [extend,dite_eq_left hi])

theorem independent_coordinates
    (hμ : iIndepFun (fun i : I => fun x : I → X => x i) μ)
    (A : K → Finset I) (hd : Pairwise (fun v w => Disjoint (A v) (A w)))
    {f : K → (I → X) → Y} (hf : ∀ v, Measurable (f v))
    (hl : ∀ v (x y : I → X), (∀ i ∈ A v, x i = y i) → f v x = f v y) :
    iIndepFun f μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    have hm : ∀ u ∈ s, MeasurableSet (sets u) := fun u hu => hs u (Finset.mem_insert_of_mem hu)
    let D := s.biUnion A
    have he : Disjoint (A v) D := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      obtain ⟨w,hw,hj⟩ := Finset.mem_biUnion.mp hi'
      exact Finset.disjoint_left.mp (hd (show v ≠ w from fun h => hv (h.symm ▸ hw))) hi hj
    obtain ⟨a,ha,ha'⟩ := event (A v) ((hf v) (hs v (Finset.mem_insert_self ..)))
      (fun x y he => by simp only [Set.mem_preimage,hl v x y he])
    have hB : MeasurableSet (⋂ w ∈ s, f w ⁻¹' sets w) :=
      s.measurableSet_biInter (fun w hw => (hf w) (hm w hw))
    obtain ⟨b,hb,hb'⟩ := event D hB (fun x y hxy => by
      simp only [Set.mem_iInter,Set.mem_preimage]
      exact forall_congr' fun w => forall_congr' fun hw => by
        rw [hl w x y (fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨w,hw,hi⟩))])
    have h := hμ.indepFun_finset (A v) D he (fun i => measurable_pi_apply i)
    rw [Finset.set_biInter_insert,Finset.prod_insert hv,← ih hm,ha',hb']
    exact h.measure_inter_preimage_eq_mul a b ha hb

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
