module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Lattice
import NonzeroQFT.SelectionSupport

/-! At any positive spacing one finite list of lattice tuples suffices
for the entire spatial variation of a separated test. Their physical
positions stay in one fixed compact set away from all diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Lattice

open Critical MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint exists_box_of_hasCompactSupport)

/-- Include zeros of the test at which its derivative need not vanish. -/
def Active (i : Separate.Test) (a : Spacing) (x : Fin i.n → Site) : Prop :=
  ∀ j, i.f j (latticePoint a.val (x j)) ≠ 0 ∨
    generator (i.f j) (latticePoint a.val (x j)) ≠ 0

theorem compact_active (i : Separate.Test) :
    ∃ K : Set (Config 2 i.n), IsCompact K ∧ (∀ y ∈ K, Function.Injective y) ∧
      ∀ (a : Spacing) (x : Fin i.n → Site), Active i a x → jointPoint a x ∈ K := by
  refine ⟨_, isCompact_pi_infinite (s := fun j => tsupport ⇑(i.f j)) i.compact, ?_, ?_⟩
  · intro y hy j k he
    by_contra hjk
    exact Set.disjoint_left.mp (i.separate hjk) (hy j) (he.symm ▸ hy k)
  · intro a x hx j
    rcases hx j with h | h
    · exact subset_tsupport _ h
    · exact generator_tsupport _ (subset_tsupport _ h)

theorem finite_active (i : Separate.Test) (a : Spacing) :
    {x : Fin i.n → Site | Active i a x}.Finite := by
  choose R hR using fun j => exists_box_of_hasCompactSupport a.property (i.compact j)
  choose T hT using fun j =>
    exists_box_of_hasCompactSupport a.property (generator_compact (i.compact j))
  refine (Fintype.piFinset (fun j => box (R j) ∪ box (T j))).finite_toSet.subset ?_
  intro x hx
  refine Fintype.mem_piFinset.mpr fun j => Finset.mem_union.mpr ?_
  rcases hx j with h | h
  · exact Or.inl (by_contra fun he => h (hR j _ he))
  · exact Or.inr (by_contra fun he => h (hT j _ he))

theorem vanishes (ν : ProbabilityMeasure (SpinConfiguration 2)) {i : Separate.Test}
    {a : Spacing} {x : Fin i.n → Site} (hx : ¬Active i a x) :
    term ν a i.l i.f x = 0 ∧ ∀ j, mark ν a i.l i.f j x = 0 := by
  unfold Active at hx
  push Not at hx
  obtain ⟨k, hk, hg⟩ := hx
  have hz (g : Fin i.n → RealTest) (h : g k (latticePoint a.val (x k)) = 0) :
      term ν a i.l g x = 0 := by
    have hc : sampleCoeff ν a (g k) (x k) = 0 := by rw [sampleCoeff, h, mul_zero]
    rw [term, Finset.prod_eq_zero (Finset.mem_univ k) hc, zero_mul]
  refine ⟨hz _ hk, fun j => ?_⟩
  rw [mark_eq, hz _ hk, mul_zero, add_zero]
  apply hz
  by_cases h : k = j
  · subst j
    rwa [Function.update_self]
  · rwa [Function.update_of_ne h]

theorem finite_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (i : Separate.Test) :
    ∃ s : Finset (Fin i.n → Site), (∀ x ∈ s, Active i a x) ∧
      value ν a i.l i.f = ∑ x ∈ s, term ν a i.l i.f x ∧
      motion ν a i.l i.f = ∑ x ∈ s, ∑ j, mark ν a i.l i.f j x := by
  classical
  let s := (finite_active i a).toFinset
  have hs (x) : x ∈ s ↔ Active i a x := (finite_active i a).mem_toFinset
  exact ⟨s, fun x h => (hs x).mp h,
    tsum_eq_sum fun x h => (vanishes ν (mt (hs x).mpr h)).1,
    tsum_eq_sum fun x h => Finset.sum_eq_zero fun j _ => (vanishes ν (mt (hs x).mpr h)).2 j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Lattice
end
