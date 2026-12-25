module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Cross
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Direction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Pair

/-! Clusters with a label which is blocked in all nine directions, lemma 10 of
research/phase-diagram/work/deficit-merge.md, and the rank of the rows of their partners. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset Module
open Table.Rank Table.Layer Table.Position

variable {ι : Type}

/-- The indices of the rows: a pair with a direction, and two lists of conditions on the first
coordinate of a label. -/
abbrev Index (ι : Type) : Type := (ι × ι × Fin 9) ⊕ (Fin 2 × ι)

open scoped Classical in
/-- The linear parts of the rows. -/
def rows (mask : Fin 2 → ι → Prop) : Index ι → ι × Fin 3 → ℤ
  | .inl (i, k, a), p => integer a p.2 * ((if p.1 = i then 1 else 0) - if p.1 = k then 1 else 0)
  | .inr (n, i), p => if mask n i ∧ p = (i, 0) then 1 else 0

open scoped Classical in
/-- The constants of the rows. -/
def offset (mask : Fin 2 → ι → Prop) (τ : Fin 2 → ℝ) : Index ι → ℝ
  | .inl _ => 0
  | .inr (n, i) => if mask n i then -τ n else 0

/-- The position of a label as a real vector. -/
def point (y : ι × Fin 3 → ℤ) (i : ι) (c : Fin 3) : ℝ := y (i, c)

variable [Fintype ι] {y : ι × Fin 3 → ℤ} {mask : Fin 2 → ι → Prop} {τ : Fin 2 → ℝ}

theorem value_pair (i k : ι) (a : Fin 9) :
    value (rows mask) (offset mask τ) y (.inl (i, k, a)) = pair a (point y i - point y k) := by
  classical
  rw [value_eq, offset, add_zero, Fintype.sum_prod_type_right, pair]
  refine sum_congr rfl fun c _ => ?_
  simp only [linear, rows, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    mul_assoc, sub_mul, ite_mul, one_mul, zero_mul, mul_sub, sum_sub_distrib]
  simp [direction, point, mul_sub]

theorem value_first {n : Fin 2} {i : ι} (h : mask n i) :
    value (rows mask) (offset mask τ) y (.inr (n, i)) = y (i, 0) - τ n := by
  classical
  rw [value_eq, sum_eq_single (i, 0)]
  · simp [linear, rows, offset, h]; ring
  · intro p _ hp; simp [linear, rows, hp]
  · intro hn; exact absurd (mem_univ _) hn

omit [Fintype ι] in
theorem hasDifference [DecidableEq ι] : HasDifference Set.univ (rows mask) (offset mask τ) := by
  intro i _ k _ c
  refine ⟨.inl (i, k, ![0, 1, 2] c), rfl, ?_⟩
  funext ⟨j, b⟩
  simp only [linear, rows, Pi.sub_apply, Pi.single_apply, Prod.mk.injEq]
  fin_cases c <;> fin_cases b <;> simp [integer]

/-- The image of a row in the space of the clusters. -/
theorem push_pair {W : Type} [DecidableEq W] (f : ι → W) (i k : ι) (a : Fin 9) (q : W) (c : Fin 3) :
    push f (linear (rows mask) (.inl (i, k, a))) (q, c) =
      direction a c * ((if q = f i then 1 else 0) - if q = f k then 1 else 0) := by
  classical
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, linear, rows, Int.cast_mul, Int.cast_sub,
    Int.cast_ite, Int.cast_one, Int.cast_zero]
  have h (m : ι) : ∑ x with f x = q, (if x = m then (1:ℝ) else 0) = if q = f m then 1 else 0 := by
    rw [sum_ite_eq']; simp [eq_comm]
  rw [← mul_sum, sum_sub_distrib, h, h]
  rfl

/-- A small cluster which stays alone up to the scale `V`, with a label which has a partner outside
of the cluster in every direction. -/
def Jam (y : ι × Fin 3 → ℤ) (g : ℝ) {u V : ℝ} (h : u ≤ V) (q : Cluster Set.univ y u) : Prop :=
  Stable Set.univ y h q ∧ ∃ i, cluster Set.univ y u i = q ∧
    ∀ a : Fin 9, ∃ k, cluster Set.univ y u k ≠ q ∧ |pair a (point y i - point y k)| ≤ g

theorem pair_swap (a : Fin 9) (v w : Fin 3 → ℝ) : |pair a (v - w)| = |pair a (w - v)| := by
  rw [pair_sub, pair_sub, abs_sub_comm]

/-- Two labels of two clusters have the distance of any other two labels, up to the diameters. -/
theorem pair_move {u g : ℝ} (hu : 0 ≤ u) {i i' k k' : ι}
    (hi : cluster Set.univ y u i = cluster Set.univ y u i')
    (hk : cluster Set.univ y u k = cluster Set.univ y u k') {a : Fin 9}
    (h : |pair a (point y i - point y k)| ≤ g) :
    |pair a (point y i' - point y k')| ≤ g + 4 * (Fintype.card ι * u) := by
  have h1 := pair_le a (y := point y i' - point y i) fun c => cluster_near hu hi.symm c
  have h2 := pair_le a (y := point y k - point y k') fun c => cluster_near hu hk c
  have e : point y i' - point y k' = (point y i' - point y i) - (point y k - point y i) +
      (point y k - point y k') := by abel
  have e' : pair a (point y i' - point y k') = pair a (point y i' - point y i) +
      pair a (point y i - point y k) + pair a (point y k - point y k') := by
    simp only [pair_sub]; ring
  rw [e']
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

omit [Fintype ι] in
/-- Two labels which are close in all coordinates join their clusters. -/
theorem merge_of_near {u V : ℝ} (h : u ≤ V) {i k : ι} (hn : ∀ c, |point y i c - point y k c| ≤ V) :
    merge Set.univ y h (cluster Set.univ y u i) = merge Set.univ y h (cluster Set.univ y u k) :=
  Quot.sound ⟨trivial, trivial, hn⟩

/-- The directions which join two clusters span at most a plane, if one of them is stable. -/
theorem join_plane {u V g : ℝ} (hu : 0 ≤ u) (h : u ≤ V)
    (hV : 3 * (g + 4 * (Fintype.card ι * u)) ≤ V) {q q' : Cluster Set.univ y u} (hq : q ≠ q')
    (hs : Stable Set.univ y h q ∨ Stable Set.univ y h q') {S : Set (Fin 9)}
    (hS : ∀ a ∈ S, ∃ i k, cluster Set.univ y u i = q ∧ cluster Set.univ y u k = q' ∧
      |pair a (point y i - point y k)| ≤ g) :
    finrank ℝ (Submodule.span ℝ (direction '' S)) ≤ 2 := by
  refine rank_le_two fun a ha b hb c hc => ?_
  by_contra hd
  obtain ⟨p, hp⟩ := cluster_surjective Set.univ y u q
  obtain ⟨p', hp'⟩ := cluster_surjective Set.univ y u q'
  have key (a) (ha : a ∈ S) : |pair a (point y p - point y p')| ≤
      g + 4 * (Fintype.card ι * u) := by
    obtain ⟨i, k, hi, hk, h1⟩ := hS a ha
    exact pair_move hu (hi.trans hp.symm) (hk.trans hp'.symm) h1
  have h1 := triple_le hd (key a ha) (key b hb) (key c hc)
  have h2 := merge_of_near (y := y) h fun c => (h1 c).trans hV
  rw [hp, hp'] at h2
  rcases hs with hs | hs
  · exact hq (hs q' h2.symm).symm
  · exact hq (hs q h2)

open scoped Classical in
/-- The partners of jammed clusters give the rank of rankgraph.md (1). -/
theorem jam_rank {u V g : ℝ} (hu : 0 ≤ u) (h : u ≤ V)
    (hV : 3 * (g + 4 * (Fintype.card ι * u)) ≤ V) (hg : g ≤ V) (B : Finset (Cluster Set.univ y u))
    (hB : ∀ q ∈ B, Jam y g h q) :
    (2 + 1/200) * (#B : ℝ) ≤ contractedRank Set.univ (rows mask) (offset mask τ) y u V := by
  let f := cluster Set.univ y u
  have hx (q : Cluster Set.univ y u) : ∃ (i : ι) (k : Fin 9 → ι), q ∈ B → f i = q ∧
      ∀ a, f (k a) ≠ q ∧ |pair a (point y i - point y (k a))| ≤ g := by
    by_cases hq : q ∈ B
    · obtain ⟨-, i, hi, hk⟩ := hB q hq
      choose k hk using hk
      exact ⟨i, k, fun _ => ⟨hi, hk⟩⟩
    · obtain ⟨i, -⟩ := cluster_surjective Set.univ y u q
      exact ⟨i, fun _ => i, fun h => absurd h hq⟩
  choose i k hik using hx
  let row (q : Cluster Set.univ y u) (a : Fin 9) (q' : Cluster Set.univ y u) (c : Fin 3) : ℝ :=
    direction a c * ((if q' = q then 1 else 0) - if q' = f (k q a) then 1 else 0)
  let X : Choice B ∅ :=
    { partner := fun q a => f (k q a)
      row := row
      axis := fun q _ => q
      line := fun _ _ _ _ => 0
      disjoint := disjoint_empty_right _
      partner_ne := fun q hq a => ((hik q hq).2 a).1
      row_self := fun q hq a => by
        funext c; simp [row, ((hik q hq).2 a).1.symm]
      row_partner := fun q hq a _ => by
        funext c; simp [row, ((hik q hq).2 a).1]
      row_zero := fun q _ a q' h1 h2 => by
        funext c; simp [row, h1, h2]
      plane := fun q hq q' => by
        by_cases e : q = q'
        · subst e
          refine rank_le_two fun a ha => ?_
          rcases ha with ha | ⟨-, ha⟩ <;> exact absurd ha ((hik q hq).2 a).1
        · refine join_plane hu h hV e (.inl (hB q hq).1) fun a ha => ?_
          rcases ha with ha | ⟨hq', ha⟩
          · exact ⟨i q, k q a, (hik q hq).1, ha, ((hik q hq).2 a).2⟩
          · exact ⟨k q' a, i q', ha, (hik q' hq').1, by
              rw [pair_swap]; exact ((hik q' hq').2 a).2⟩
      axis_ne := fun _ h => absurd h (notMem_empty _)
      line_self := fun _ h => absurd h (notMem_empty _)
      line_zero := fun _ h => absurd h (notMem_empty _) }
  have hp : Paired Set.univ (rows mask) (offset mask τ) y u V B ∅ := by
    refine ⟨X, fun _ _ => 1, fun _ _ => one_ne_zero, ?_⟩
    rintro r (⟨q, hq, a, rfl⟩ | ⟨_, h, _⟩)
    · refine Submodule.subset_span ⟨_, ⟨.inl (i q, k q a, a), ?_, rfl⟩, ?_⟩
      · change |value _ _ _ _| ≤ V
        rw [value_pair]
        exact ((hik q hq).2 a).2.trans hg
      · funext ⟨q', c⟩
        rw [push_pair]
        simp only [reflect, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        rw [show cluster Set.univ y u (i q) = q from (hik q hq).1]
    · exact absurd h (notMem_empty _)
  simpa using paired_rank hp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
