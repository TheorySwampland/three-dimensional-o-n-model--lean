module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Noise

/-! A family of pair tables compatible with restriction to any two subfamilies of slots.
This makes the old table left in an insertion a table of the original family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series
open Walk (Entry Joint)

variable {V : Type}

/-- A series for each pair of tables. -/
abbrev Form (V : Type) := (a b : Entry V) → Series (Joint a b) ℝ

/-- Its coefficient on the entire pair. -/
def value (F : Form V) (a b : Entry V) : ℝ := F a b univ

/-- The family on a restriction, with no change of the left and right sides. -/
def Natural (F : Form V) : Prop := ∀ (a b : Entry V) {r s : ℕ} (i : Fin r ↪ Fin a.1)
    (j : Fin s ↪ Fin b.1), pull (i.sumMap j) (F a b) = F ⟨r,a.2 ∘ i⟩ ⟨s,b.2 ∘ j⟩

/-- The part with a given side and a given degree. -/
def piece (s : Bool) (d : ℕ) (F : Form V) : Form V := fun a b => grade s d (F a b)

/-- The table of orders one to three on a given side. -/
def firstThree (s : Bool) (F : Form V) : Form V := fun a b => low s (F a b)

/-- The family with the two sides exchanged. -/
def turn (F : Form V) : Form V :=
  fun a b => pull (Equiv.sumComm _ _).toEmbedding (F b a)

section Pull

variable {I I' J J' : Type}

theorem map_side (i : I' ↪ I) (j : J' ↪ J) (x : I' ⊕ J') :
    side (i.sumMap j x) = side x := by rcases x with x | x <;> rfl

theorem map_on (i : I' ↪ I) (j : J' ↪ J) (s : Bool) (B : Finset (I' ⊕ J')) :
    On s (B.map (i.sumMap j)) ↔ On s B := by
  refine ⟨fun h x hx => (map_side i j x).symm.trans (h _ (mem_map_of_mem _ hx)),fun h x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact (map_side _ _ _).trans (h y hy)

theorem map_pure (i : I' ↪ I) (j : J' ↪ J) (B : Finset (I' ⊕ J')) :
    Table.Partition.Pure (B.map (i.sumMap j)) ↔ Table.Partition.Pure B := by
  rw [Table.Partition.Pure, Table.Partition.Pure, card_map]
  refine and_congr_left fun _ => ⟨fun h x hx y hy => ?_,fun h x hx y hy => ?_⟩
  · have h1 := h _ (mem_map_of_mem _ hx) _ (mem_map_of_mem _ hy)
    rwa [map_side, map_side] at h1
  · obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_map.mp hy
    rw [map_side, map_side, h x' hx' y' hy']

theorem swap_on (s : Bool) (B : Finset (I ⊕ J)) :
    On s (B.map (Equiv.sumComm _ _).toEmbedding) ↔ On (!s) B := by
  have h1 (x : I ⊕ J) : side (Equiv.sumComm I J x) = !side x := by rcases x with x | x <;> rfl
  refine ⟨fun h x hx => ?_,fun h x hx => ?_⟩
  · have h2 := h _ (mem_map_of_mem _ hx)
    simp only [Equiv.coe_toEmbedding,h1] at h2
    rw [← h2, Bool.not_not]
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    simp only [Equiv.coe_toEmbedding,h1,h y hy,Bool.not_not]

end Pull

variable {F G : Form V}

theorem Natural.add (h : Natural F) (h' : Natural G) : Natural (F + G) := by
  intro a b r s i j
  simp only [Pi.add_apply, ← h a b i j, ← h' a b i j]
  rfl

theorem Natural.sub (h : Natural F) (h' : Natural G) : Natural (F - G) := by
  intro a b r s i j
  simp only [Pi.sub_apply, pull_sub, h a b i j, h' a b i j]

theorem Natural.mul (h : Natural F) (h' : Natural G) : Natural (F * G) := by
  intro a b r s i j
  simp only [Pi.mul_apply, pull_mul, h a b i j, h' a b i j]

theorem Natural.piece (h : Natural F) (s : Bool) (d : ℕ) : Natural (piece s d F) := by
  intro a b r l i j
  simp only [Pair.piece, grade, ← h a b i j]
  exact pull_cut _ _ _ (fun B => by simp only [map_on,card_map]) _

theorem Natural.firstThree (h : Natural F) (s : Bool) : Natural (firstThree s F) :=
  ((h.piece s 1).add (h.piece s 2)).add (h.piece s 3)

theorem Natural.turn (h : Natural F) : Natural (turn F) := by
  intro a b r s i j
  simp only [Pair.turn, ← h b a j i]
  ext B
  simp only [pull, map_map]
  congr 2
  ext x
  rcases x with x | x <;> rfl

theorem value_turn (F : Form V) (a b : Entry V) : value (turn F) a b = value F b a := by
  rw [value, turn, pull, map_univ_equiv, value]

theorem turn_piece (F : Form V) (s : Bool) (d : ℕ) :
    turn (piece s d F) = piece (!s) d (turn F) := by
  funext a b
  ext B
  simp only [turn, piece, grade, pull, cut, swap_on, card_map]

theorem turn_mul (F G : Form V) : turn (F * G) = turn F * turn G := by
  funext a b
  simp only [turn, Pi.mul_apply, pull_mul]

theorem Natural.perm (h : Natural F) (r : ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → V) (b : Entry V) :
    value F ⟨r,x ∘ π⟩ b = value F ⟨r,x⟩ b := by
  let e := π.sumCongr (Equiv.refl (Fin b.1))
  have h1 : pull e.toEmbedding (F ⟨r,x⟩ b) = F ⟨r,x ∘ π⟩ b :=
    h ⟨r,x⟩ b π.toEmbedding (Function.Embedding.refl _)
  rw [value, ← h1, pull, map_univ_equiv, value]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
