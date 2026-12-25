module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Past

/-! The two rounds through the visited sites, followed by the other sites, read
every coordinate exactly once, moderate.md, section 四. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Visit

open MeasureTheory Function

variable {I C : Type} {n m : ℕ} [DecidableEq I] [DecidableEq C]
  {V : Visit I C n m} {D : Data I C} {K : ℝ} {ω : Fin n → Bool} {z z' : Table I C}

/-- The step in the round `r` for the coordinate `k` of the site `i`. -/
def step (r : Fin 3) (i : Fin n) (k : Fin (m + 1)) : Step n m := toLex (r, toLex (i, k))

theorem step_surjective (j : Step n m) : ∃ r i k, j = step r i k :=
  ⟨(ofLex j).1, (ofLex (ofLex j).2).1, (ofLex (ofLex j).2).2, rfl⟩

theorem step_lt {r r' : Fin 3} {i i' : Fin n} {k k' : Fin (m + 1)} :
    step r i k < step r' i' k' ↔ r < r' ∨ r = r' ∧ (i < i' ∨ i = i' ∧ k < k') := by
  rw [step, step, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]

omit [DecidableEq I] [DecidableEq C] in
theorem coord_step (r : Fin 3) (i : Fin n) (k : Fin (m + 1)) : (V.scheme ω).coord (step r i k) =
    (if r = 2 then V.rest i else V.site i, V.axes k) := rfl

omit [DecidableEq I] [DecidableEq C] in
theorem act_step (r : Fin 3) (i : Fin n) (k : Fin (m + 1)) : (V.scheme ω).act (step r i k) =
    if r = 0 then V.pick ω i else if r = 1 then (V.pick ω i)ᶜ else Set.univ := rfl

namespace Valid

variable (hV : V.Valid D K)
include hV

/-- The rows which are known before a visit. -/
theorem read_iff (i : Fin n) (v : I) :
    v ∈ V.read i ω z ↔ ∃ j < i, v = V.site j ∧ z ∈ V.pick ω j := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    rw [hV.read_zero _ _ _ rfl]
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    exact fun j hj => absurd hj (Nat.not_lt_zero _)
  | succ i ih =>
    rw [hV.read_succ ⟨i, by omega⟩ ⟨i + 1, hi⟩ ω z rfl, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, hj.trans (Nat.lt_succ_self i), h⟩
      · exact ⟨_, Nat.lt_succ_self i, h⟩
    · rintro ⟨j, hj, h⟩
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h1 | h1
      · exact Or.inl ⟨j, h1, h⟩
      · have : j = ⟨i, by omega⟩ := Fin.ext h1
        exact Or.inr (this ▸ h)

theorem measurableSet_pick (i : Fin n) : MeasurableSet (V.pick ω i) := by
  by_cases h : ω i = true
  · simp only [pick, h, and_true]
    exact measurableSet_le measurable_const (hV.measurable_x i ω)
  · simp only [pick, h, and_false, Set.ofPred_false, MeasurableSet.empty, Bool.false_eq_true]

/-- The rows known before the visit are in the past of every step of the visit. -/
theorem read_past {r : Fin 3} {i : Fin n} {k : Fin (m + 1)} {v : I} (hv : v ∈ V.read i ω z)
    (c : C) : (v, c) ∈ (V.scheme ω).past (step r i k) z := by
  obtain ⟨j, hj, rfl, hz⟩ := (hV.read_iff i v).mp hv
  obtain ⟨l, rfl⟩ := hV.axes_bijective.2 c
  refine Scheme.mem_past.mpr ⟨step 0 j l, step_lt.mpr ?_, hz, rfl⟩
  rcases (Fin.zero_le r).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, Or.inl hj⟩

theorem pick_known {i : Fin n} (h : ∀ v ∈ V.read i ω z, ∀ c, z (v, c) = z' (v, c)) :
    z ∈ V.pick ω i ↔ z' ∈ V.pick ω i := by
  change V.l ≤ V.x i ω z ∧ _ ↔ V.l ≤ V.x i ω z' ∧ _
  rw [hV.known_x i ω z z' h]

theorem proper : (V.scheme ω).Proper := by
  constructor
  · intro j
    obtain ⟨r, i, k, rfl⟩ := step_surjective j
    rw [act_step]
    split_ifs
    · exact hV.measurableSet_pick i
    · exact (hV.measurableSet_pick i).compl
    · exact MeasurableSet.univ
  · intro j z z' h
    obtain ⟨r, i, k, rfl⟩ := step_surjective j
    have h1 := hV.pick_known (i := i) (ω := ω) (z := z) (z' := z') fun v hv c =>
      h _ (hV.read_past hv c)
    rw [act_step]
    split_ifs
    · exact h1
    · exact not_congr h1
    · exact Iff.rfl
  · intro j z hz hj
    obtain ⟨r, i, k, rfl⟩ := step_surjective j
    obtain ⟨j', hlt, hz', he⟩ := Scheme.mem_past.mp hj
    obtain ⟨r', i', k', rfl⟩ := step_surjective j'
    rw [coord_step, coord_step, Prod.mk.injEq] at he
    obtain ⟨hs, hk⟩ := he
    replace hk := hV.axes_bijective.1 hk
    rw [step_lt] at hlt
    rw [act_step] at hz hz'
    have h2 : i' = i := by
      split_ifs at hs
      · exact hV.rest_injective hs
      · exact (hV.site_ne_rest _ _ hs.symm).elim
      · exact (hV.site_ne_rest _ _ hs).elim
      · exact hV.site_injective hs
    subst h2 hk
    have h3 : r' < r := by simpa using hlt
    split_ifs at hs with h4 h5 h5
    · exact absurd (h4 ▸ h5 ▸ h3) (lt_irrefl _)
    · exact (hV.site_ne_rest _ _ hs.symm).elim
    · exact (hV.site_ne_rest _ _ hs).elim
    · have h6 : r' = 0 ∧ r = 1 := by
        clear hz hz' hj hs hlt
        omega
      rw [h6.1, ite_eq_left rfl] at hz'
      rw [h6.2, ite_eq_right (by decide), ite_eq_left rfl] at hz
      exact hz hz'
  · intro z κ
    obtain ⟨v, c⟩ := κ
    obtain ⟨k, rfl⟩ := hV.axes_bijective.2 c
    rcases hV.site_or_rest v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · by_cases hz : z ∈ V.pick ω i
      · exact ⟨step 0 i k, hz, rfl⟩
      · exact ⟨step 1 i k, hz, rfl⟩
    · exact ⟨step 2 i k, Set.mem_univ z, rfl⟩

end Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Visit
end
