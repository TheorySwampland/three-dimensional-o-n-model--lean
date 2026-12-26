module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Scale

/-! Finite families of returning radii. A new radius below all the previous
ones satisfies every required pairwise test by finite intersection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cycle

open Collision Filter
open Cloud (Stage)
open scoped Topology

variable (q : Cycle)

/-- Large finite sets obeying common one-radius and ordered two-radius tests. -/
def fan : Filter (Finset ℝ) where
  sets := {D | ∃ (n : ℕ) (P : ℝ → Prop) (R : ℝ → ℝ → Prop),
    (∀ᶠ r in (q.radial : Filter ℝ), P r) ∧
    (∀ᶠ s in (q.radial : Filter ℝ), ∀ᶠ r in (q.radial : Filter ℝ), R s r) ∧
    ∀ B : Finset ℝ, n ≤ B.card → (∀ r ∈ B, P r) →
      (∀ s ∈ B, ∀ r ∈ B, r < s → R s r) → B ∈ D}
  univ_sets := ⟨0, fun _ => True, fun _ _ => True, Eventually.of_forall fun _ => trivial,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial,
    fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro D E ⟨n,P,R,hp,hr,hD⟩ h
    exact ⟨n,P,R,hp,hr,fun B hn hP hR => h (hD B hn hP hR)⟩
  inter_sets := by
    rintro D E ⟨n,P,R,hp,hr,hD⟩ ⟨m,Q,S,hq,hs,hE⟩
    refine ⟨max n m, fun r => P r ∧ Q r, fun s r => R s r ∧ S s r, hp.and hq,
      (hr.and hs).mono fun _ h => h.1.and h.2, ?_⟩
    intro B hB hP hR
    exact ⟨hD B (max_le_iff.mp hB).1 (fun r i => (hP r i).1)
        (fun s i r j h => (hR s i r j h).1),
      hE B (max_le_iff.mp hB).2 (fun r i => (hP r i).2)
        (fun s i r j h => (hR s i r j h).2)⟩

private theorem choose_radii {P : ℝ → Prop} {R : ℝ → ℝ → Prop}
    (hp : ∀ᶠ r in (q.radial : Filter ℝ), P r)
    (hr : ∀ᶠ s in (q.radial : Filter ℝ), ∀ᶠ r in (q.radial : Filter ℝ), R s r) (n : ℕ) :
    ∃ B : Finset ℝ, n ≤ B.card ∧ (∀ s ∈ B, P s) ∧
      (∀ s ∈ B, ∀ r ∈ B, r < s → R s r) := by
  let Q (s : ℝ) := (0 < s ∧ P s) ∧ ∀ᶠ r in (q.radial : Filter ℝ), R s r
  have hq : ∀ᶠ s in (q.radial : Filter ℝ), Q s := (q.radial_pos.and hp).and hr
  suffices h : ∃ B : Finset ℝ, n ≤ B.card ∧ (∀ s ∈ B, Q s) ∧
      (∀ s ∈ B, ∀ r ∈ B, r < s → R s r) by
    obtain ⟨B,hB,hQ,hR⟩ := h
    exact ⟨B,hB,fun s hs => (hQ s hs).1.2,hR⟩
  induction n with
  | zero => exact ⟨∅, Nat.zero_le _, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨B,hB,hQ,hR⟩ := ih
    have hsmall : ∀ᶠ r in (q.radial : Filter ℝ), ∀ s ∈ B, r < s ∧ R s r := by
      refine (eventually_all_finset B).mpr fun s hs => ?_
      exact ((eventually_lt_nhds (hQ s hs).1.1).filter_mono
        (q.radial_le.trans nhdsWithin_le_nhds)).and (hQ s hs).2
    obtain ⟨a,ha,hl⟩ := (hq.and hsmall).exists
    have hn : a ∉ B := fun h => lt_irrefl _ (hl a h).1
    refine ⟨insert a B, by rw [Finset.card_insert_of_notMem hn]; exact Nat.succ_le_succ hB,
      ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hi
      · exact ha
      · exact hQ s hi
    intro s hs r hmem hlt
    rcases Finset.mem_insert.mp hs with rfl | hi
    · rcases Finset.mem_insert.mp hmem with rfl | hj
      · exact (lt_irrefl _ hlt).elim
      · exact (hlt.asymm (hl _ hj).1).elim
    · rcases Finset.mem_insert.mp hmem with rfl | hj
      · exact (hl _ hi).2
      · exact hR s hi r hj hlt

instance : q.fan.NeBot := by
  refine neBot_iff.mpr fun he => ?_
  have h : (∅ : Set (Finset ℝ)) ∈ q.fan := by rw [he]; simp
  obtain ⟨n,P,R,hp,hr,hD⟩ := h
  obtain ⟨B,hB,hP,hR⟩ := q.choose_radii hp hr n
  exact hD B hB hP hR

theorem tendsto_card : Tendsto (fun B : Finset ℝ => B.card) q.fan atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  exact ⟨n, fun _ => True, fun _ _ => True, Eventually.of_forall fun _ => trivial,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial, fun _ hn _ _ => hn⟩

theorem fan_all {P : ℝ → Prop} (hp : ∀ᶠ r in (q.radial : Filter ℝ), P r) :
    ∀ᶠ B in q.fan, ∀ r ∈ B, P r :=
  ⟨0, P, fun _ _ => True, hp, Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial,
    fun _ _ hP _ => hP⟩

theorem fan_pairs {P : ℝ → ℝ → Prop}
    (hp : ∀ᶠ s in (q.radial : Filter ℝ), ∀ᶠ r in (q.radial : Filter ℝ), P s r) :
    ∀ᶠ B in q.fan, ∀ s ∈ B, ∀ r ∈ B, r < s → P s r :=
  ⟨0, fun _ => True, P, Eventually.of_forall fun _ => trivial, hp, fun _ _ _ hP => hP⟩

def spread : Filter (Finset ℝ × Stage) := q.fan.curry (stage q.main : Filter Stage)

instance : q.spread.NeBot := by
  refine neBot_iff.mpr fun h => ?_
  have he : ∀ᶠ _ in q.spread, False := eventually_false_iff_eq_bot.mpr h
  obtain ⟨_, hf⟩ := (eventually_curry_iff.mp he).exists
  exact hf.exists.choose_spec

theorem spread_fst : Tendsto Prod.fst q.spread q.fan :=
  tendsto_fst.mono_left curry_le_prod

theorem spread_snd : Tendsto Prod.snd q.spread (stage q.main : Filter Stage) :=
  tendsto_snd.mono_left curry_le_prod

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cycle
end
