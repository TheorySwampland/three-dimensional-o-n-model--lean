module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Layout
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Sum

/-! The two sides of a marked configuration. A part on just one side must touch a coarse label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

open Table.Partition (Within)

/-- The two endpoints of each label in the component. -/
abbrev ends (D : Finset (Tag f n)) : Finset (Endpoint f n) := Mirror.over Prod.fst D

/-- Labels carrying the coarse kernel and its shift. -/
def shifted (f n : ℕ) : Finset (Tag f n) := univ.map .inr

theorem card_ends (D : Finset (Tag f n)) : #(ends D) = 2 * #D := by
  have h : ends D = D ×ˢ univ := by ext; simp [ends, mem_over]
  rw [h, card_product, card_univ, Fintype.card_bool, mul_comm]

theorem card_shifted (D : Finset (Tag f n)) :
    #(Price.coarse (ends (shifted f n)) (ends D)) = 2 * #(D ∩ shifted f n) := by
  rw [Block.card_coarse, ← card_ends]
  congr 1
  ext
  simp [ends, mem_over]

/-- For shift zero the two ends lie on opposite sides. Any other shift places them both
on the same side, according to its sign. -/
def front (z : Tag f n → Mark) : Finset (Endpoint f n) :=
  univ.filter fun i => 0 < (z i.1).2.2 ∨ ((z i.1).2.2 = 0 ∧ i.2 = true)

theorem mem_front {z : Tag f n → Mark} {a : Tag f n} {t : Bool} :
    (a,t) ∈ front z ↔ 0 < (z a).2.2 ∨ ((z a).2.2 = 0 ∧ t = true) := by
  simp [front]

theorem mem_shifted {e : Fin n} : (Sum.inr e : Tag f n) ∈ shifted f n := by
  exact mem_map.2 ⟨e, mem_univ _, rfl⟩

theorem not_mem_shifted {e : Fin f} : (Sum.inl e : Tag f n) ∉ shifted f n := by
  simp [shifted]

/-- On fine ends, the group is exactly the face. -/
theorem group_of_fine {z : Tag f n → Mark} {i : Endpoint f n}
    (hz : ∀ e : Fin f, (z (.inl e)).2.2 = 0) (hi : i ∉ ends (shifted f n)) :
    group i = .inl (decide (i ∈ front z)) := by
  rcases i with ⟨e | e, t⟩
  · simp [group, mem_front, hz]
  · exact (hi (mem_over.2 (show (Sum.inr e : Tag f n) ∈ shifted f n from mem_shifted))).elim

theorem allowed {z : Tag f n → Mark} {π : Finpartition (ends D)}
    (hz : ∀ e : Fin f, (z (.inl e)).2.2 = 0)
    (hπ : ∀ P ∈ π.parts, ¬ Within group P) :
    Block.Allowed π (front z) (ends (shifted f n)) := by
  intro P hP
  constructor
  · by_contra! he
    have hc : #P ≤ 1 := by omega
    exact hπ P hP fun _ hi _ hj => congrArg group (card_le_one.1 hc _ hi _ hj)
  · intro hs
    by_contra! he
    refine hπ P hP fun i hi j hj => ?_
    rw [group_of_fine hz (he i hi), group_of_fine hz (he j hj)]
    rcases hs with hs | hs
    · simp [hs hi, hs hj]
    · simp [disjoint_left.1 hs hi, disjoint_left.1 hs hj]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
