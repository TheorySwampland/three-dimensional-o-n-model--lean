module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Count
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! A block which meets both sides of a separation of the labels stays present, when all close
pairs lie on one side, lemma 9 of research/phase-diagram/work/deficit-merge.md, and the diameter
of a cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset

variable {ι : Type} [DecidableEq ι] {K : Frame ι}

/-- A block with labels on both sides. -/
def Crosses (p : Option ι → Prop) (C : Finset (Option ι)) : Prop := (∃ k ∈ C, p k) ∧ ∃ k ∈ C, ¬ p k

theorem Crosses.step {p : Option ι → Prop} {j : ℕ} {s s' : State ι} (h : Step K j s s')
    (hp : ∀ f g, Near (K.near j) (K.point f) (K.point g) → (p (some f) ↔ p (some g)))
    (hs : ∃ C ∈ s.blocks, Crosses p C) : ∃ C ∈ s'.blocks, Crosses p C := by
  obtain ⟨B, hB, hx⟩ := hs
  cases h with
  | @last C f g c hC =>
    refine ⟨B, mem_erase.2 ⟨?_, hB⟩, hx⟩
    rintro rfl
    obtain ⟨⟨k, hk, h1⟩, l, hl, h2⟩ := hx
    have h := hp f g c.near
    have hm (q) (hq : q ∈ B) : p q ↔ p (some f) := by
      by_cases e : q = some f
      · rw [e]
      by_cases e' : q = some g
      · rw [e', h]
      · have : q ∈ State.rest B f g := mem_rest.2 ⟨e', e, hq⟩
        rw [hC] at this; exact absurd this (notMem_empty _)
    exact h2 ((hm l hl).2 ((hm k hk).1 h1))
  | @merge C f g c hC =>
    by_cases e : B = C
    · subst e
      refine ⟨_, mem_insert_self _ _, ?_⟩
      have h := hp f g c.near
      have hg : some g ∈ B.erase (some f) :=
        mem_erase.2 ⟨fun e => c.ne (Option.some.inj e).symm, c.right⟩
      have hm (P : Option ι → Prop) (hP : P (some f) → P (some g)) (hk : ∃ k ∈ B, P k) :
          ∃ k ∈ B.erase (some f), P k := by
        obtain ⟨k, hk, h1⟩ := hk
        by_cases e : k = some f
        · exact ⟨_, hg, hP (e ▸ h1)⟩
        · exact ⟨k, mem_erase.2 ⟨e, hk⟩, h1⟩
      exact ⟨hm p h.1 hx.1, hm (fun k => ¬ p k) (fun a b => a (h.2 b)) hx.2⟩
    · exact ⟨B, mem_insert_of_mem (mem_erase.2 ⟨e, hB⟩), hx⟩
  | @split C f g U c hU =>
    by_cases e : B = C
    · subst e
      have h := hp f g c.near
      have hopp : ∃ k ∈ State.rest B f g, (p k ↔ ¬ p (some f)) := by
        obtain ⟨⟨k, hk, h1⟩, l, hl, h2⟩ := hx
        by_cases hf : p (some f)
        · exact ⟨l, mem_rest.2 ⟨fun e => h2 (e ▸ h.1 hf), fun e => h2 (e ▸ hf), hl⟩, by simp [h2, hf]⟩
        · exact ⟨k, mem_rest.2 ⟨fun e => hf (h.2 (e ▸ h1)), fun e => hf (e ▸ h1), hk⟩, by simp [h1, hf]⟩
      obtain ⟨k, hk, h1⟩ := hopp
      have cross (E : Finset (Option ι)) (q : Option ι) (hq : p q ↔ p (some f)) (hqE : q ∈ E)
          (hkE : k ∈ E) : Crosses p E := by
        by_cases hf : p (some f)
        · exact ⟨⟨q, hqE, hq.2 hf⟩, k, hkE, fun a => (h1.1 a) hf⟩
        · exact ⟨⟨k, hkE, h1.2 hf⟩, q, hqE, fun a => hf (hq.1 a)⟩
      by_cases hkU : k ∈ U
      · exact ⟨_, mem_insert_self _ _, cross _ (some f) Iff.rfl (mem_insert_self _ _)
          (mem_insert_of_mem hkU)⟩
      · exact ⟨_, mem_insert_of_mem (mem_insert_self _ _), cross _ (some g) h.symm
          (mem_insert_self _ _) (mem_insert_of_mem (mem_sdiff.2 ⟨hk, hkU⟩))⟩
    · exact ⟨B, mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨e, hB⟩)), hx⟩

theorem Crosses.reach {p : Option ι → Prop} {D : Finset (Finset (Option ι))} {J t : ℕ}
    {s : State ι} (h : Reach K 0 J (initial D) t s)
    (hp : ∀ l ≤ t + 1, ∀ f g, Near (K.near l) (K.point f) (K.point g) → (p (some f) ↔ p (some g)))
    (hs : ∃ C ∈ D, Crosses p C) : ∃ C ∈ s.blocks, Crosses p C := by
  induction h with
  | start => exact hs
  | step _ _ k ih => exact Crosses.step k (hp _ le_rfl) (ih hp)
  | next _ _ _ ih => exact ih fun l hl => hp l (hl.trans (Nat.le_succ _))

variable {V : Type} [Fintype V]

/-- The graph of the close vertices. -/
def graph (x : V × Fin 3 → ℤ) (w : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ Table.Layer.Step Set.univ x w i j
  symm := ⟨fun i j h => ⟨h.1.symm, trivial, trivial, fun a => by
    rw [abs_sub_comm]; exact h.2.2.2 a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
theorem walk_near {x : V × Fin 3 → ℤ} {w : ℝ} {i j : V} (p : (graph x w).Walk i j) (a : Fin 3) :
    |(x (i, a) : ℝ) - x (j, a)| ≤ p.length * w := by
  induction p with
  | nil => simp
  | cons h p ih =>
    refine (abs_sub_le _ _ _).trans ((add_le_add (h.2.2.2 a) ih).trans_eq ?_)
    rw [SimpleGraph.Walk.length_cons]; push_cast; ring

/-- The vertices of a cluster are close, up to the number of all vertices. -/
theorem cluster_near {x : V × Fin 3 → ℤ} {w : ℝ} (hw : 0 ≤ w) {i j : V}
    (h : Table.Layer.cluster Set.univ x w i = Table.Layer.cluster Set.univ x w j) (a : Fin 3) :
    |(x (i, a) : ℝ) - x (j, a)| ≤ Fintype.card V * w := by
  classical
  have hr : (graph x w).Reachable i j := by
    have hg : Relation.EqvGen (Table.Layer.Step Set.univ x w) i j := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel i j h =>
      by_cases e : i = j
      · rw [e]
      · exact SimpleGraph.Adj.reachable ⟨e, h⟩
    | refl i => exact .refl i
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  obtain ⟨p⟩ := hr
  refine (walk_near p.toPath.1 a).trans (mul_le_mul_of_nonneg_right ?_ hw)
  exact_mod_cast p.toPath.2.length_lt.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
