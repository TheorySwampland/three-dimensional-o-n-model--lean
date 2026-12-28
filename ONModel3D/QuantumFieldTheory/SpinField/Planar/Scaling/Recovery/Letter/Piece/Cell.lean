module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Interval

/-! A height cell is a union of complete projection cells. The
subdivisions on all tiles are translates of the same partition,
with the physical odd width shared by both levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open StatisticalMechanics Stress.Fixed.Construction.Mesh.Root
open Window (Near)
open scoped Classical

abbrev Coarse (q : ℕ) := Near × Index q
abbrev Fine (q r : ℕ) := Near × Index q × Index r

def room (c : Site) (L : ℕ) (i : Site) {q : ℕ} (a : Index q) : Finset Site :=
  (Block.tile c L i).filter fun x => Inside (next a (position c L i x))

def cell (c : Site) (L : ℕ) (i : Site) {q r : ℕ} (a : Index q × Index r) : Finset Site :=
  (room c L i a.1).filter fun x => Inside (next a.2 (next a.1 (position c L i x)))

def rooms (c : Site) (L : ℕ) (v : Site) (q : ℕ) (j : Coarse q) :=
  room c L (v + j.1.val) j.2

def cells (c : Site) (L : ℕ) (v : Site) (q r : ℕ) (j : Fine q r) :=
  cell c L (v + j.1.val) j.2

def parent {q r : ℕ} (a : Fine q r) : Coarse q := (a.1,a.2.1)

variable {c i v x z : Site} {L q r : ℕ}

theorem subset_tile {j : Index q × Index r} : cell c L i j ⊆ Block.tile c L i :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem subset_room {j : Fine q r} : cells c L v q r j ⊆ rooms c L v q (parent j) :=
  Finset.filter_subset _ _

theorem room_inside {j : Coarse q} : rooms c L v q j ⊆ Block.ball c L v 3 := by
  intro x hx
  have ht : x ∈ Block.tile c L (v + j.1.val) := (Finset.mem_filter.mp hx).1
  rw [Block.mem_ball,Block.mem_tile.mp ht,mem_move]
  exact j.1.property

theorem cell_inside (j : Fine q r) : cells c L v q r j ⊆ Block.ball c L v 3 :=
  subset_room.trans room_inside

theorem rooms_disjoint (c : Site) (L : ℕ) (v : Site) (q : ℕ) :
    Pairwise fun i j => Disjoint (rooms c L v q i) (rooms c L v q j) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  refine Finset.disjoint_left.mpr fun x hx hz => h ?_
  obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hx
  obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hz
  have he : i = j := Subtype.ext (add_left_cancel (Block.tile_unique hi hj))
  subst j
  exact congrArg (i,·) (unique ha hb)

theorem cells_disjoint (c : Site) (L : ℕ) (v : Site) (q r : ℕ) :
    Pairwise fun i j => Disjoint (cells c L v q r i) (cells c L v q r j) := by
  rintro ⟨i,a,d⟩ ⟨j,b,e⟩ h
  refine Finset.disjoint_left.mpr fun x hx hz => h ?_
  obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hx
  obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hz
  have he : (i,a) = (j,b) := by
    by_contra hh
    exact Finset.disjoint_left.mp (rooms_disjoint c L v q hh) hi hj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact congrArg (fun t => (i,a,t)) (unique ha hb)

theorem cover (hq : 0 < q) (c : Site) (L : ℕ) (v : Site) :
    Finset.univ.biUnion (rooms c L v q) = Block.ball c L v 3 := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,_,hj⟩
    exact room_inside hj
  intro hx
  obtain ⟨b,hb,he⟩ := Finset.mem_map.mp (Block.mem_ball.mp hx)
  have ht : x ∈ Block.tile c L (v+b) := Block.mem_tile.mpr he.symm
  obtain ⟨a,ha⟩ := (position_inside ht).exists_next hq
  exact ⟨(⟨b,hb⟩,a),Finset.mem_univ _,Finset.mem_filter.mpr ⟨ht,ha⟩⟩

theorem child (hr : 0 < r) {j : Coarse q} (hx : x ∈ rooms c L v q j) :
    ∃ k : Fine q r, parent k = j ∧ x ∈ cells c L v q r k := by
  have hh := (Finset.mem_filter.mp hx).2
  obtain ⟨a,ha⟩ := Inside.exists_next hh hr
  exact ⟨(j.1,j.2,a),rfl,Finset.mem_filter.mpr ⟨hx,ha⟩⟩

theorem rooms_small (hq : 0 < q) {j : Coarse q}
    (hx : x ∈ rooms c L v q j) (hz : z ∈ rooms c L v q j) :
    ‖x-z‖ ≤ (q : ℝ)⁻¹ * Block.width L :=
  position_close (by positivity) (close hq (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2)

theorem cells_small (hq : 0 < q) (hr : 0 < r) {j : Fine q r}
    (hx : x ∈ cells c L v q r j) (hz : z ∈ cells c L v q r j) :
    ‖x-z‖ ≤ (r : ℝ)⁻¹ * Block.width L := by
  have h := close hr (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2
  rw [factor] at h
  have hu : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  exact position_close (by positivity)
    ((le_mul_of_one_le_left (norm_nonneg _) hu).trans h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
