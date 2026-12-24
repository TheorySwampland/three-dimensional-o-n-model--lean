module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Boundary
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The outer neighbours of a joined set with joined complement are joined by
nearest-neighbour paths which stay within distance one of the outer neighbours,
and whose length is at most the volume of a slightly larger box,
continuity/road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {S : Set Site} {x y z c : Site} {e f : LatticeBond} {l : ℕ}

theorem dist_le_iff {n : ℕ} : dist x y ≤ (n:ℝ) ↔ ∀ i, |x i - y i| ≤ (n:ℤ) := by
  rw [dist_pi_le_iff (Nat.cast_nonneg n)]
  refine forall_congr' fun i => ?_
  rw [Int.dist_eq]
  norm_cast

theorem mem_move_box : x ∈ move c (box l) ↔ ∀ i, |x i - c i| ≤ (l:ℤ) := by
  rw [show x = c + (x-c) by abel, mem_move, Pressure.box_mem_iff]
  simp [abs_le]

/-- The sites next to a set. -/
def outer (S : Set Site) : Set Site := {y | y ∉ S ∧ ∃ x ∈ S, (linked Set.univ).Adj x y}

/-- The sites within distance one of the outer neighbours. -/
def rim (S : Set Site) : Set Site := {z | ∃ u ∈ outer S, dist z u ≤ 1}

theorem outer_subset_rim : outer S ⊆ rim S := fun y hy => ⟨y, hy, by simp⟩

theorem step_abs (h : (linked Set.univ).Adj x y) (i : Fin 3) : |x i - y i| ≤ 1 := by
  have := (dist_le_iff (n := 1)).mp (by simpa using Scalar.graph_step h) i
  simpa using this

theorem rim_near (hz : z ∈ rim S) : ∃ x ∈ S, dist z x ≤ 2 := by
  obtain ⟨u, ⟨_, x, hx, hu⟩, hz⟩ := hz
  refine ⟨x, hx, (dist_triangle z u x).trans ?_⟩
  have := Scalar.graph_step hu
  rw [dist_comm] at this
  linarith

theorem rim_subset (hS : S ⊆ (move c (box l) : Set Site)) :
    rim S ⊆ (move c (box (l+2)) : Set Site) := by
  intro z hz
  obtain ⟨x, hx, hd⟩ := rim_near hz
  have h₁ := (dist_le_iff (n := 2)).mp (by simpa using hd)
  have h₂ := mem_move_box.mp (hS hx)
  refine mem_move_box.mpr fun i => ?_
  have := h₁ i
  have := h₂ i
  rw [abs_le] at *
  push_cast at *
  omega

/-- The end of a crossing bond outside the set. -/
def outEnd (S : Set Site) (e : LatticeBond) : Site := if e.1 ∈ S then target e else e.1

theorem outEnd_mem (he : e ∈ crossing S) : outEnd S e ∈ outer S := by
  have ha : (linked Set.univ).Adj e.1 (target e) :=
    linked_step (Set.mem_univ _) (Set.mem_univ _)
  unfold outEnd
  split
  · rename_i h
    exact ⟨fun h' => he (iff_of_true h h'), e.1, h, ha⟩
  · rename_i h
    exact ⟨h, target e, by_contra fun h' => he (iff_of_false h h'), ha.symm⟩

theorem exists_outEnd (hy : y ∈ outer S) : ∃ e ∈ crossing S, outEnd S e = y := by
  obtain ⟨hy, x, hx, ha⟩ := hy
  obtain ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Scalar.graph_adj.mp ha
  · exact ⟨e, fun h => hy (h.mp hx), ite_eq_left hx⟩
  · exact ⟨e, fun h => hy (h.mpr hx), ite_eq_right hy⟩

/-- The corners of a unit square with one outer neighbour are joined. -/
theorem square_reachable (he : e ∈ crossing S) (h : Share S e f) :
    (linked (rim S)).Reachable (outEnd S e) (outEnd S f) := by
  obtain ⟨_, x, i, j, hij, hx, hy⟩ := h
  let Q : Set Site := {z | z = x ∨ z = x + Pi.single i 1 ∨ z = x + Pi.single j 1 ∨
    z = x + Pi.single i 1 + Pi.single j 1}
  have hend {g : LatticeBond} (hg : g ∈ square x i j) : outEnd S g ∈ Q := by
    have hc : x + Pi.single j 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single j (1:ℤ) :=
      add_right_comm _ _ _
    unfold outEnd
    rcases hg with rfl | rfl | rfl | rfl <;> split <;> simp [Q, target, hc]
  have hbound {z : Site} (hz : z ∈ Q) (k : Fin 3) : x k ≤ z k ∧ z k ≤ x k + 1 := by
    have hs (m : Fin 3) : (Pi.single m (1:ℤ) : Site) k = if k = m then 1 else 0 :=
      Pi.single_apply _ _ _
    have : ¬ (k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, by omega⟩
    all_goals
      simp only [Pi.add_apply, hs]
      split_ifs <;> simp_all
  have hQ : Q ⊆ rim S := fun z hz => ⟨_, outEnd_mem he, by
    have h₁ := hbound hz
    have h₂ := hbound (hend hx)
    have : dist z (outEnd S e) ≤ ((1:ℕ):ℝ) := dist_le_iff.mpr fun k => by
      have := h₁ k
      have := h₂ k
      rw [abs_le]
      push_cast
      omega
    simpa using this⟩
  have h₀ : x ∈ Q := .inl rfl
  have h₁ : x + Pi.single i 1 ∈ Q := .inr (.inl rfl)
  have h₂ : x + Pi.single j 1 ∈ Q := .inr (.inr (.inl rfl))
  have h₃ : x + Pi.single i 1 + Pi.single j 1 ∈ Q := .inr (.inr (.inr rfl))
  have hr {z : Site} (hz : z ∈ Q) : (linked (rim S)).Reachable x z := by
    rcases hz with rfl | rfl | rfl | rfl
    · exact .rfl
    · exact (linked_step (hQ h₀) (hQ h₁)).reachable
    · exact (linked_step (hQ h₀) (hQ h₂)).reachable
    · exact (linked_step (hQ h₀) (hQ h₁)).reachable.trans (linked_step (hQ h₁) (hQ h₃)).reachable
  exact (hr (hend hx)).symm.trans (hr (hend hy))

theorem outer_reachable (hS : Joined S) (hS' : Joined Sᶜ) (hx : x ∈ outer S) (hy : y ∈ outer S) :
    (linked (rim S)).Reachable x y := by
  obtain ⟨e, he, rfl⟩ := exists_outEnd hx
  obtain ⟨f, hf, rfl⟩ := exists_outEnd hy
  have h := crossing_connected hS hS' he hf
  suffices f ∈ crossing S ∧ (linked (rim S)).Reachable (outEnd S e) (outEnd S f) from this.2
  clear hf hy
  induction h with
  | refl => exact ⟨he, .rfl⟩
  | tail _ hs ih => exact ⟨hs.1, ih.2.trans (square_reachable ih.1 hs)⟩

/-- A path in a finite set can be chosen simple, so its length is below the
number of sites. -/
theorem short_path {A : Finset Site} (h : (linked (A : Set Site)).Reachable x y) (hx : x ∈ A) :
    ∃ w : (linked (A : Set Site)).Walk x y, w.IsPath ∧ w.length < A.card ∧
      ∀ z ∈ w.support, z ∈ A := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hs : ∀ z ∈ w.support, z ∈ A := fun z hz =>
    reachable_mem (w.takeUntil z hz).reachable hx
  refine ⟨w, hw, ?_, hs⟩
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← SimpleGraph.Walk.length_support,
    ← List.toFinset_card_of_nodup hw.support_nodup]
  exact Finset.card_le_card fun z hz => hs z (List.mem_toFinset.mp hz)

/-- Two outer neighbours of a filled block are joined by a simple path near
the outer neighbours, of length at most polynomial in the diameter. -/
theorem outer_path (hS : Joined S) (hS' : Joined Sᶜ) (hb : S ⊆ (move c (box l) : Set Site))
    (hx : x ∈ outer S) (hy : y ∈ outer S) :
    ∃ w : (linked (rim S)).Walk x y, w.IsPath ∧ w.length < (2*l+5)^3 ∧
      ∀ z ∈ w.support, z ∈ rim S := by
  have hf : (rim S).Finite := (move c (box (l+2))).finite_toSet.subset (rim_subset hb)
  have h := outer_reachable hS hS' hx hy
  have he : rim S = (hf.toFinset : Set Site) := hf.coe_toFinset.symm
  have hc : hf.toFinset.card ≤ (2*l+5)^3 := by
    refine (Finset.card_le_card (t := move c (box (l+2))) fun z hz => ?_).trans_eq ?_
    · exact rim_subset hb (hf.mem_toFinset.mp hz)
    · rw [move, Finset.card_map, Pressure.box_card]
      ring
  rw [he] at h
  obtain ⟨w, hw, hl, hs⟩ := short_path h (hf.mem_toFinset.mpr (outer_subset_rim hx))
  have hle : linked (hf.toFinset : Set Site) ≤ linked (rim S) := linked_mono he.symm.subset
  refine ⟨w.mapLe hle, (SimpleGraph.Walk.isPath_mapLe hle).mpr hw, ?_, fun z hz => ?_⟩
  · rw [SimpleGraph.Walk.length_mapLe]
    exact hl.trans_le hc
  · rw [SimpleGraph.Walk.support_mapLe_eq_support] at hz
    exact hf.mem_toFinset.mp (hs z hz)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
