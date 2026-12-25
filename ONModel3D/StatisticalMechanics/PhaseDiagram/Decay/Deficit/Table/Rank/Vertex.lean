module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Sound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Direction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Average

/-! The mean rank at one vertex with nine directions,
the table of positive/rankgraph.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

variable {V : Type} [DecidableEq V]

/-- The rank of the directions with a partner in `A`. -/
def front (σ : Fin 9 → V) (A : Finset V) : ℕ :=
  finrank ℝ (Submodule.span ℝ (direction '' {a | σ a ∈ A}))

/-- The two diagonals of the plane orthogonal to the axis `n`. -/
def diagonal : Fin 3 → Fin 9 × Fin 9 := ![(7,8), (5,6), (3,4)]

theorem total_le (σ : Fin 9 → V) (w : ℕ → ℕ) (f : V → ℕ)
    (hf : ∀ v, f v < 512 ∧ ∀ a : Fin 9, (f v).testBit a = true → σ a = v) (l : List V)
    (nd : l.Nodup) : ∀ (m s : ℕ) (A₀ : Finset V), m < 512 →
      (∀ a : Fin 9, m.testBit a = true → σ a ∈ A₀) →
      total w (l.map f) m s ≤ ∑ A ∈ l.toFinset.powerset, w (s + #A) * front σ (A₀ ∪ A) := by
  induction l with
  | nil =>
    intro m s A₀ hm h
    simp only [List.map_nil, total, List.toFinset_nil, powerset_empty, sum_singleton, card_empty,
      add_zero, union_empty]
    exact Nat.mul_le_mul_left _ (rankCode_le hm h)
  | cons x l ih =>
    intro m s A₀ hm h
    rw [List.nodup_cons] at nd
    have nx : x ∉ l.toFinset := by rw [List.mem_toFinset]; exact nd.1
    rw [List.map_cons, total, List.toFinset_cons, sum_powerset_insert nx]
    refine Nat.add_le_add (ih nd.2 m s A₀ hm h) ?_
    refine (ih nd.2 (m ||| f x) (s+1) (insert x A₀) ?_ ?_).trans (le_of_eq ?_)
    · exact Nat.or_lt_two_pow (n := 9) hm (hf x).1
    · intro a ha
      rw [Nat.testBit_or, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact mem_insert_of_mem (h a ha)
      · rw [(hf x).2 a ha]
        exact mem_insert_self _ _
    · refine sum_congr rfl fun A hA => ?_
      have : x ∉ A := fun h' => nx (mem_powerset.mp hA h')
      rw [card_insert_of_notMem this, insert_union, union_insert, show s + 1 + #A = s + (#A + 1) by ring]

/-- At least four coplanar groups give the mean rank `2+1/15`. Three groups give two and
are the three coordinate planes. -/
theorem vertex_bound (σ : Fin 9 → V)
    (plane : ∀ v, finrank ℝ (Submodule.span ℝ (direction '' {a | σ a = v})) ≤ 2) :
    31/15 ≤ average (fun A => front σ A) (univ.image σ) ∨
      2 ≤ average (fun A => front σ A) (univ.image σ) ∧
        ∀ n, σ (diagonal n).1 = σ (diagonal n).2 := by
  let s : ℕ → V := fun k => σ (Fin.ofNat 9 k)
  have hs : ∀ a : Fin 9, s a = σ a := fun a =>
    congrArg σ (Fin.ext (Nat.mod_eq_of_lt a.2))
  have hmask : ∀ k ≤ 9, ∀ v, mask s k v < 512 ∧
      ∀ a : Fin 9, (mask s k v).testBit a = true → σ a = v := fun k hk v =>
    ⟨(mask_lt s k v).trans_le (Nat.pow_le_pow_right (by norm_num) hk), fun a ha => by
      rw [testBit_mask, hs] at ha
      exact ha.2⟩
  have key := leaf_of_plane s fun k hk v =>
    (rankCode_le (hmask k hk v).1 (hmask k hk v).2).trans (plane v)
  have hQ : (part s 9).toFinset = univ.image σ := by
    ext v
    rw [List.mem_toFinset, mem_part, mem_image]
    constructor
    · rintro ⟨a, _, h⟩
      exact ⟨Fin.ofNat 9 a, mem_univ _, h⟩
    · rintro ⟨a, _, h⟩
      exact ⟨a, a.2, (hs a).trans h⟩
  have hj : (part s 9).length = #(univ.image σ) := by
    rw [← hQ, List.toFinset_card_of_nodup (nodup_part s 9)]
  have bound := total_le σ (fun t => t.factorial * (#(univ.image σ) - t).factorial) (mask s 9)
    (hmask 9 le_rfl) (part s 9) (nodup_part s 9) 0 0 ∅ (by norm_num) (by simp)
  rw [hQ] at bound
  simp only [zero_add, empty_union] at bound
  rw [leaf] at key
  simp only [List.length_map, hj] at key
  have avg : ((total (fun t => t.factorial * (#(univ.image σ) - t).factorial)
      ((part s 9).map (mask s 9)) 0 0 : ℕ) : ℝ) / (#(univ.image σ) + 1).factorial ≤
        average (fun A => front σ A) (univ.image σ) := by
    rw [average]
    gcongr
    exact_mod_cast bound
  have pos : (0:ℝ) < (#(univ.image σ) + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  generalize total (fun t => t.factorial * (#(univ.image σ) - t).factorial)
    ((part s 9).map (mask s 9)) 0 0 = t at key avg
  cases h3 : Nat.beq #(univ.image σ) 3
  · rw [h3, Bool.cond_false, Bool.and_eq_true] at key
    left
    refine le_trans ?_ avg
    rw [le_div_iff₀ pos]
    have := Nat.ble_eq.mp key.2
    have : (31:ℝ) * (#(univ.image σ) + 1).factorial ≤ 15 * t := by exact_mod_cast this
    linarith
  · rw [h3, Bool.cond_true, Bool.and_eq_true] at key
    right
    refine ⟨le_trans ?_ avg, ?_⟩
    · rw [le_div_iff₀ pos]
      have := Nat.ble_eq.mp key.1
      rw [Nat.beq_eq.mp h3]
      norm_num [Nat.factorial]
      exact this
    · have pair := key.2
      rw [paired, List.all_eq_true] at pair
      have get : ∀ d ∈ [384, 96, 24], ∃ v, ∀ a : Fin 9, d.testBit a = true → σ a = v := by
        intro d hd
        have h := pair d hd
        rw [List.any_eq_true] at h
        obtain ⟨m, hm, h⟩ := h
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
        refine ⟨v, fun a ha => (hmask 9 le_rfl v).2 a ?_⟩
        have e := Nat.beq_eq.mp h
        rw [← e, Nat.testBit_and, Bool.and_eq_true] at ha
        exact ha.1
      intro n
      fin_cases n
      · obtain ⟨v, h⟩ := get 384 (by simp)
        exact (h 7 (by decide)).trans (h 8 (by decide)).symm
      · obtain ⟨v, h⟩ := get 96 (by simp)
        exact (h 5 (by decide)).trans (h 6 (by decide)).symm
      · obtain ⟨v, h⟩ := get 24 (by simp)
        exact (h 3 (by decide)).trans (h 4 (by decide)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
