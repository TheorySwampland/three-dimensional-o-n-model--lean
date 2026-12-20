module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepChoice
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

/-! One independent fair bit per address. Only the address selected as
the representative of an infinite orbit will be read. All permutations
of the addresses preserve the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

open ProbabilityTheory

def coinLaw : Measure (Address → Bool) :=
  Measure.infinitePi fun _ => uniformOn Set.univ

instance : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance

theorem coinLaw_preserving (e : Equiv.Perm Address) :
    MeasurePreserving (fun c : Address → Bool => c ∘ e) coinLaw coinLaw :=
  ⟨Measurable.of_eval fun i => measurable_pi_apply (e i),
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ => uniformOn (Set.univ : Set Bool)) e.injective⟩

theorem coinLaw_pattern (S : Finset Address) (b : Address → Bool) :
    coinLaw {c | ∀ i ∈ S, c i = b i} = ((2 : ℝ≥0∞)⁻¹) ^ S.card := by
  change coinLaw (Set.pi (S : Set Address) (fun i => {b i})) = _
  rw [coinLaw,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (b i))]
  simp only [uniformOn_univ,Measure.count_singleton,Fintype.card_bool,Nat.cast_ofNat,
    one_div,Finset.prod_const]

theorem coinLaw_pair_eq (i j : Address) (h : i ≠ j) (a b : Bool) :
    coinLaw {c | c i = a ∧ c j = b} = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
  classical
  simpa [h,h.symm] using coinLaw_pattern {i,j} (fun k => if k = i then a else b)

theorem coinLaw_pair (i j : Address) (h : i ≠ j) (a b : Bool) :
    0 < coinLaw {c | c i = a ∧ c j = b} := by
  rw [coinLaw_pair_eq i j h]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness)))

theorem coinLaw_distinct_orbits {ω : Network} {p q : Address}
    (hp : InfiniteOrbit ω p) (hq : InfiniteOrbit ω q) (h : ¬ SameOrbit ω p q) (a b : Bool) :
    coinLaw {c | flipChoice ω c p = a ∧ flipChoice ω c q = b} = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
  simp only [flipChoice_of_infinite _ hp,flipChoice_of_infinite _ hq]
  exact coinLaw_pair_eq _ _ (representative_ne hp hq h) a b

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
