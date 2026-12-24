module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Percolation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The clusters, blocks, representatives, radii and weights of a random set of
sites are random variables. All of them are built with countably many operations
from the events that a site belongs to the set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {D K B : Ω → Set Site}

/-- Every site belongs to the random set on a measurable event. -/
def IsRandom (D : Ω → Set Site) : Prop := ∀ x, MeasurableSet {ω | x ∈ D ω}

theorem IsRandom.compl (h : IsRandom D) : IsRandom fun ω => (D ω)ᶜ := fun x => (h x).compl

theorem IsRandom.near (h : IsRandom D) (d : ℕ) : IsRandom fun ω => near (D ω) d := fun x => by
  have he : {ω | x ∈ Geometry.near (D ω) d} =
      ⋃ y, {ω | y ∈ D ω} ∩ {_ω | dist x y ≤ (d:ℝ)} := by
    ext ω
    simp [Geometry.near]
  rw [he]
  exact .iUnion fun y => (h y).inter (.const _)

theorem IsRandom.reachable (h : IsRandom D) (x y : Site) :
    MeasurableSet {ω | (linked (D ω)).Reachable x y} := by
  refine Scalar.measurableSet_reachable (fun x y => ?_) x y
  have he : {ω | (linked (D ω)).Adj x y} = {ω | x ∈ D ω} ∩ ({ω | y ∈ D ω} ∩
      {_ω | ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1}) := by
    ext ω
    exact linked_adj
  rw [he]
  exact (h x).inter ((h y).inter (.const _))

theorem IsRandom.cluster (h : IsRandom D) (a : Site) : IsRandom fun ω => cluster (D ω) a :=
  h.reachable a

theorem IsRandom.fill (h : IsRandom K) : IsRandom fun ω => fill (K ω) := fun x => by
  have he : {ω | x ∈ Geometry.fill (K ω)} =
      {ω | Set.Infinite {y | (linked (K ω)ᶜ).Reachable x y}}ᶜ := by
    ext ω
    exact Set.not_infinite.symm
  rw [he]
  exact (Scalar.measurableSet_infinite fun y => h.compl.reachable x y).compl

theorem IsRandom.hull (h : IsRandom D) (a : Site) : IsRandom fun ω => hull (D ω) a :=
  (h.cluster a).fill

theorem IsRandom.retained (h : IsRandom D) : IsRandom fun ω => retained (D ω) := fun x => by
  have he : {ω | x ∈ Geometry.retained (D ω)} =
      ⋂ a, ({ω | a ∈ D ω} ∩ {ω | x ∈ Geometry.hull (D ω) a})ᶜ := by
    ext ω
    simp [Geometry.retained, imp_iff_not_or]
  rw [he]
  exact .iInter fun a => ((h a).inter (h.hull a x)).compl

theorem IsRandom.block (h : IsRandom D) (x : Site) : IsRandom fun ω => block (D ω) x := fun y => by
  have he : {ω | y ∈ Retain.block (D ω) x} = ⋃ a, {ω | a ∈ D ω} ∩
      ({ω | x ∈ Geometry.hull (D ω) a} ∩ {ω | y ∈ Geometry.hull (D ω) a}) := by
    ext ω
    simp [Retain.block]
  rw [he]
  exact .iUnion fun a => (h a).inter ((h.hull a x).inter (h.hull a y))

theorem IsRandom.outer (h : IsRandom B) : IsRandom fun ω => outer (B ω) := fun y => by
  have he : {ω | y ∈ Geometry.outer (B ω)} = {ω | y ∈ B ω}ᶜ ∩
      ⋃ x, {ω | x ∈ B ω} ∩ {_ω | (linked Set.univ).Adj x y} := by
    ext ω
    simp [Geometry.outer]
  rw [he]
  exact (h y).compl.inter (.iUnion fun x => (h x).inter (.const _))

theorem IsRandom.first (h : IsRandom B) (x₀ : Site) : Measurable fun ω => first x₀ (B ω) := by
  let M (x : Site) : Set Ω := {ω | x ∈ B ω} ∩ ⋂ y, {ω | y ∈ B ω → toLex x ≤ toLex y}
  have hM (x : Site) : MeasurableSet (M x) := (h x).inter (.iInter fun y => by
    have he : {ω | y ∈ B ω → toLex x ≤ toLex y} = {ω | y ∈ B ω}ᶜ ∪ {_ω | toLex x ≤ toLex y} := by
      ext ω
      simp [imp_iff_not_or]
    rw [he]
    exact (h y).compl.union (.const _))
  have hmem (ω : Ω) (x : Site) : ω ∈ M x ↔ x ∈ B ω ∧ ∀ y ∈ B ω, toLex x ≤ toLex y := by
    simp [M]
  refine measurable_to_countable' fun x => ?_
  have he : (fun ω => Retain.first x₀ (B ω)) ⁻¹' {x} =
      M x ∪ ((⋃ y, M y)ᶜ ∩ {_ω | x₀ = x}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion, hmem, Set.mem_ofPred_eq]
    by_cases hx : ∃ x ∈ B ω, ∀ y ∈ B ω, toLex x ≤ toLex y
    · have hs := hx.choose_spec
      rw [Retain.first, dite_eq_left hx]
      constructor
      · rintro rfl
        exact .inl hs
      · rintro (h | h)
        · exact toLex.injective (le_antisymm (hs.2 x h.1) (h.2 _ hs.1))
        · exact (h.1 hx).elim
    · rw [Retain.first, dite_eq_right hx]
      constructor
      · exact fun h => .inr ⟨hx, h⟩
      · rintro (h | h)
        · exact (hx ⟨x, h⟩).elim
        · exact h.2
  rw [he]
  exact (hM x).union ((MeasurableSet.iUnion hM).compl.inter (.const _))

theorem IsRandom.agent (h : IsRandom D) (x : Site) : Measurable fun ω => agent (D ω) x :=
  (h.block x).outer.first x

private theorem measurable_least {T : Ω → Set ℕ} (h : ∀ n, MeasurableSet {ω | n ∈ T ω}) :
    Measurable fun ω => sInf (T ω) := by
  refine measurable_of_Iic fun n => ?_
  have he : (fun ω => sInf (T ω)) ⁻¹' Set.Iic n =
      (⋃ m, {ω | m ∈ T ω} ∩ {_ω | m ≤ n}) ∪ (⋃ m, {ω | m ∈ T ω})ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro hl
      by_cases hn : ∃ m, m ∈ T ω
      · exact .inl ⟨_, Nat.sInf_mem hn, hl⟩
      · exact .inr hn
    · rintro (⟨m, hm, hl⟩ | hn)
      · exact (Nat.sInf_le hm).trans hl
      · have : T ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m hm => hn ⟨m, hm⟩
        rw [this, Nat.sInf_empty]
        exact n.zero_le
  rw [he]
  exact (MeasurableSet.iUnion fun m => (h m).inter (.const _)).union (MeasurableSet.iUnion h).compl

theorem IsRandom.radius (h : IsRandom D) (x : Site) : Measurable fun ω => radius (D ω) x := by
  refine measurable_least fun l => ?_
  have he : {ω | l ∈ {l : ℕ | ∀ a ∈ D ω, (∃ y ∈ Geometry.hull (D ω) a, dist x y ≤ 2) →
      ∀ y ∈ Geometry.hull (D ω) a, dist x y ≤ l}} =
      ⋂ a, ({ω | a ∈ D ω} ∩ ((⋃ y, {ω | y ∈ Geometry.hull (D ω) a} ∩ {_ω | dist x y ≤ 2}) ∩
        ⋃ y, {ω | y ∈ Geometry.hull (D ω) a} ∩ {_ω | ¬ dist x y ≤ l}))ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
      Set.mem_iUnion, not_and, not_exists, not_not]
  rw [he]
  exact .iInter fun a => ((h a).inter ((MeasurableSet.iUnion fun y =>
    (h.hull a y).inter (.const _)).inter (MeasurableSet.iUnion fun y =>
      (h.hull a y).inter (.const _)))).compl

theorem IsRandom.reach (h : IsRandom D) (x : Site) : Measurable fun ω => reach (D ω) x := by
  refine measurable_least fun l => ?_
  have he : {ω | l ∈ {l : ℕ | ∀ z, dist x z ≤ (l + 2 : ℕ) → Retain.radius (D ω) z ≤ l}} =
      ⋂ z, {_ω | ¬ dist x z ≤ (l + 2 : ℕ)} ∪ {ω | Retain.radius (D ω) z ≤ l} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, ← imp_iff_not_or]
  rw [he]
  exact .iInter fun z => (MeasurableSet.const _).union
    (measurableSet_le (h.radius z) measurable_const)

theorem IsRandom.weight (h : IsRandom D) (e : LatticeBond) :
    Measurable fun ω => weight (D ω) e :=
  ((((measurable_from_top (f := fun n : ℕ => (n:ℝ))).comp (h.reach e.1)).const_mul 2).add_const 5
    |>.pow_const 6).const_mul 3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
