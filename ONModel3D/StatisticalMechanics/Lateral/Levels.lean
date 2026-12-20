module

public import ONModel3D.StatisticalMechanics.Prism.Column

/-! Grouping insertion sites by their height in ising-ii/lateral.md, lines 18–30
and os/vector/surface.md, lines 78–88. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

def foot (k : Fin 3) (x : Site) : Site := x - Pi.single k (x k)

def atLevel (k : Fin 3) (I : Finset Site) (s : ℤ) : Finset Site :=
  I.filter fun x => x k = s

theorem foot_add (k : Fin 3) (x : Site) : foot k x + Pi.single k (x k) = x :=
  sub_add_cancel _ _

theorem disjoint_foot (k : Fin 3) (S : Finset Site) {x y : Site}
    (he : x k = y k) (hd : Disjoint (move x S) (move y S)) :
    Disjoint (move (foot k x) S) (move (foot k y) S) := by
  have hm {u z : Site} (hz : z ∈ move (foot k u) S) :
      z + Pi.single k (u k) ∈ move u S := by
    obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hz
    change foot k u + a = z at heq
    rw [← heq, add_right_comm, foot_add]
    exact (mem_move u a).mpr ha
  apply Finset.disjoint_left.mpr
  intro z hx hy
  exact Finset.disjoint_left.mp hd (hm hx) (by rw [he]; exact hm hy)

variable (k : Fin 3) (I : Finset Site) (s : ℤ) (n : ℕ)

private theorem level_filter (hi : ∀ x ∈ I, s ≤ x k ∧ x k < s + n) (l : ℕ) :
    atLevel k I (s + l) = I.filter (fun x => (x k - s).toNat = l) := by
  ext x
  simp only [atLevel, Finset.mem_filter]
  exact and_congr_right fun hx => by have := hi x hx; omega

private theorem level_range (hi : ∀ x ∈ I, s ≤ x k ∧ x k < s + n) :
    ∀ x ∈ I, (x k - s).toNat ∈ Finset.range n := by
  intro x hx
  have := hi x hx
  rw [Finset.mem_range]
  omega

theorem prod_levels (hi : ∀ x ∈ I, s ≤ x k ∧ x k < s + n) (f : Site → ℝ) :
    (∏ l ∈ Finset.range n, ∏ x ∈ atLevel k I (s + l), f x) = ∏ x ∈ I, f x := by
  simp_rw [level_filter k I s n hi]
  exact Finset.prod_fiberwise_of_maps_to (g := fun x : Site => (x k - s).toNat)
    (level_range k I s n hi) f

theorem sum_levels (hi : ∀ x ∈ I, s ≤ x k ∧ x k < s + n) (f : Site → ℝ) :
    (∑ l ∈ Finset.range n, ∑ x ∈ atLevel k I (s + l), f x) = ∑ x ∈ I, f x := by
  simp_rw [level_filter k I s n hi]
  exact Finset.sum_fiberwise_of_maps_to (g := fun x : Site => (x k - s).toNat)
    (level_range k I s n hi) f

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
