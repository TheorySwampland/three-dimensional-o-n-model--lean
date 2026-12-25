module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Input
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The rows which are known at a visit and the coordinates which are read by a step of its
scheme, moderate.md, section 四, paragraph 揭示次序. A step never reads a row which a not later
visit has used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

namespace Visit

variable {I C : Type} {n m : ℕ} {V : Visit I C n m}

/-- The step of the round `r` which reads the coordinate `k` of the site `i`. -/
def slot (r : Fin 3) (i : Fin n) (k : Fin (m + 1)) : Step n m := toLex (r, toLex (i, k))

theorem slot_cases {P : Step n m → Prop} (h : ∀ r i k, P (slot r i k)) (j : Step n m) : P j :=
  h (ofLex j).1 (ofLex (ofLex j).2).1 (ofLex (ofLex j).2).2

theorem slot_lt {r r' : Fin 3} {i i' : Fin n} {k k' : Fin (m + 1)} :
    slot r i k < slot r' i' k' ↔ r < r' ∨ r = r' ∧ (i < i' ∨ i = i' ∧ k < k') := by
  simp [slot, Prod.Lex.toLex_lt_toLex]

theorem slot_injective {r r' : Fin 3} {i i' : Fin n} {k k' : Fin (m + 1)}
    (h : slot r i k = slot r' i' k') : r = r' ∧ i = i' ∧ k = k' := by
  simpa [slot] using h

variable (V) in
theorem coord_slot (ω : Fin n → Bool) (r : Fin 3) (i : Fin n) (k : Fin (m + 1)) :
    (V.scheme ω).coord (slot r i k) = (if r = 2 then V.rest i else V.site i, V.axes k) := rfl

variable (V) in
theorem act_slot (ω : Fin n → Bool) (r : Fin 3) (i : Fin n) (k : Fin (m + 1)) :
    (V.scheme ω).act (slot r i k) =
      if r = 0 then V.pick ω i else if r = 1 then (V.pick ω i)ᶜ else Set.univ := rfl

variable [DecidableEq I] [DecidableEq C] {D : Data I C} {K : ℝ}

namespace Valid

theorem mem_read (hV : V.Valid D K) (i : Fin n) (ω : Fin n → Bool) (z : Table I C) (v : I) :
    v ∈ V.read i ω z ↔ ∃ j < i, v = V.site j ∧ z ∈ V.pick ω j := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp [hV.read_zero ⟨0, hi⟩ ω z rfl, Fin.lt_def]
  | succ i ih =>
    rw [hV.read_succ ⟨i, by omega⟩ ⟨i + 1, hi⟩ ω z rfl v, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, hj.trans (Fin.mk_lt_mk.2 i.lt_succ_self), h⟩
      · exact ⟨_, Fin.mk_lt_mk.2 i.lt_succ_self, h⟩
    · rintro ⟨j, hj, h⟩
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h' | h'
      · exact .inl ⟨j, h', h⟩
      · rw [show j = ⟨i, by omega⟩ from Fin.ext h'] at h
        exact .inr h

theorem site_notMem (hV : V.Valid D K) (i : Fin n) (ω : Fin n → Bool) (z : Table I C) :
    V.site i ∉ V.read i ω z := by
  rw [hV.mem_read]
  rintro ⟨j, hj, h, -⟩
  exact hj.ne (hV.site_injective h).symm

/-- A step of the first round has no information on the later visits, and no other step
changes what a visit has used. -/
theorem coord_notMem (hV : V.Valid D K) {ω : Fin n → Bool} {r : Fin 3} {i j : Fin n}
    {k : Fin (m + 1)} (h : r = 0 → i ≤ j) {z : Table I C}
    (hz : z ∈ (V.scheme ω).act (slot r j k)) :
    ((V.scheme ω).coord (slot r j k)).1 ∉ V.read i ω z := by
  rw [hV.mem_read]
  rintro ⟨u, hu, he, hp⟩
  rw [act_slot] at hz
  rw [coord_slot] at he
  fin_cases r
  · exact absurd (hu.trans_le (h rfl)) (by simp [hV.site_injective he])
  · rw [← hV.site_injective he] at hp
    exact hz hp
  · exact hV.site_ne_rest _ _ he.symm

/-- What is predicted at the visit `i` does not see the other rows. -/
theorem update_eq (hV : V.Valid D K) {ω : Fin n → Bool} {i : Fin n} {κ : I × C} {z : Table I C}
    (h : κ.1 ∉ V.read i ω z) (t : ℝ) :
    V.x i ω (Function.update z κ t) = V.x i ω z ∧ V.d i ω (Function.update z κ t) = V.d i ω z := by
  have e : ∀ v ∈ V.read i ω z, ∀ k, z (v, k) = Function.update z κ t (v, k) := fun v hv k => by
    rw [Function.update_of_ne]
    rintro rfl
    exact h hv
  exact ⟨(hV.known_x i ω _ _ e).symm, (hV.known_d i ω _ _ e).symm⟩

theorem knows (hV : V.Valid D K) (i : Fin n) (ω : Fin n → Bool) {X : Type} (f : ℝ → ℝ → X) :
    Knows (V.read i ω) fun z => f (V.x i ω z) (V.d i ω z) := fun z z' h => by
  simp only [hV.known_x i ω z z' h, hV.known_d i ω z z' h]

/-- The event of a step does not see the coordinate of the step. -/
theorem act_update (hV : V.Valid D K) (ω : Fin n → Bool) (j : Step n m) (z : Table I C) (t : ℝ) :
    Function.update z ((V.scheme ω).coord j) t ∈ (V.scheme ω).act j ↔
      z ∈ (V.scheme ω).act j := by
  induction j using slot_cases with | h r i k
  have h (c : C) := (hV.update_eq (κ := (V.site i, c)) (hV.site_notMem i ω z) t).1
  rw [act_slot, coord_slot]
  fin_cases r <;> simp [pick, h]

theorem measurable_pick (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) :
    MeasurableSet (V.pick ω i) :=
  (measurableSet_le measurable_const (hV.measurable_x i ω)).inter (.const _)

theorem measurable_act (hV : V.Valid D K) (ω : Fin n → Bool) (j : Step n m) :
    MeasurableSet ((V.scheme ω).act j) := by
  induction j using slot_cases with | h r i k
  have h := hV.measurable_pick ω i
  rw [act_slot]
  split_ifs
  exacts [h, h.compl, .univ]

/-- The past of the first reading at the visit `i` consists of the known rows. -/
theorem mem_past (hV : V.Valid D K) {ω : Fin n → Bool} {i : Fin n} {z : Table I C} {κ : I × C}
    (h : κ ∈ (V.scheme ω).past (slot 0 i 0) z) : κ.1 ∈ V.read i ω z := by
  classical
  simp only [Scheme.past, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨j, ⟨hj, hz⟩, rfl⟩ := h
  induction j using slot_cases with | h r u k
  rw [slot_lt] at hj
  obtain ⟨rfl, hu⟩ : r = 0 ∧ u < i := by simpa using hj
  exact (hV.mem_read i ω z _).2 ⟨u, hu, by simp [coord_slot], by simpa [act_slot] using hz⟩

/-- The events of the first round up to the visit `j` do not use a later coin. -/
theorem act_congr (hV : V.Valid D K) {i j : Fin n} (hij : j < i) (k : Fin (m + 1))
    (ω : Fin n → Bool) (b : Bool) (u : Step n m) (hu : u ≤ slot 0 j k) :
    (V.scheme (Function.update ω i b)).act u = (V.scheme ω).act u := by
  induction u using slot_cases with | h r v k'
  obtain ⟨rfl, hv⟩ : r = 0 ∧ v ≤ j := by
    rcases hu.lt_or_eq with h | h
    · rw [slot_lt] at h
      rcases h with h | ⟨h, h' | ⟨h', -⟩⟩
      · simp at h
      · exact ⟨h, h'.le⟩
      · exact ⟨h, h'.le⟩
    · obtain ⟨h, h', -⟩ := slot_injective h
      exact ⟨h, h'.le⟩
  have h := (hV.causal v (Function.update ω i b) ω fun w hw =>
    Function.update_of_ne ((hw.trans_le hv).trans hij).ne _ _).2.1
  simp only [act_slot, ite_true, pick, h, Function.update_of_ne (hv.trans_lt hij).ne]

end Valid

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
