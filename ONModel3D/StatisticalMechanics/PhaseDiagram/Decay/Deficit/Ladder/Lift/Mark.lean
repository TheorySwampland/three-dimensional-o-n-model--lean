module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Insert
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Mark

/-! Splitting the mark of an inserted row between the low kernel and the older table. The
argument includes the unmarked case, with the same two summands. See positive/insert.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Finset Matrix Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Pick Old Full Split insertion)

variable {V C : Type} [Fintype V] [DecidableEq V] {K J n d : ℕ} (site : Fin K → V) (m : ℕ)

/-- Give the mark to the chosen side of the split, if that side contains the first slot. -/
def tag (I : Option (Set V)) (t : Bool) : Option (Set V) := if t then I else none

/-- The first position is new if and only if `t` is true. -/
def choose (d : ℕ) [NeZero d] (t : Bool) (k : ℕ) (S : Pick d k) : Prop :=
  if t then Pick.origin d k ∈ S.1 else Pick.origin d k ∉ S.1

instance (d : ℕ) [NeZero d] (t : Bool) (k : ℕ) : DecidablePred (choose d t k) := fun S => by
  unfold choose; cases t <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> infer_instance

open scoped Classical in
/-- The lifted kernel with the optional mark. -/
def tagged (j : Fin K) (I : Option (Set V)) (U : (Fin d → V) → ℝ) (x : Fin d → Slot V K) : ℝ :=
  if Marked I (sites x) then kernel site m j U x else 0

omit [Fintype V] [DecidableEq V] in
theorem marked_fresh [NeZero d] {k : ℕ} (S : Pick d k) (h : Pick.origin d k ∈ S.1)
    (x : Fin (d+k) → V) (I : Option (Set V)) :
    Marked I (S.split x).1 ↔ Marked I x := by
  rcases I with _ | I
  · exact Iff.rfl
  have h1 : (S.split x).1 0 = x (Pick.origin d k) := congrArg x (S.equiv_zero_of_mem h)
  exact ⟨fun ⟨_,h2⟩ => ⟨by have := NeZero.pos d; omega,h1 ▸ (show (S.split x).1 0 ∈ I from h2)⟩,
    fun ⟨_,h2⟩ => ⟨NeZero.pos d,h1.symm ▸ (show x (Pick.origin d k) ∈ I from h2)⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem marked_old [NeZero d] {k : ℕ} (S : Pick d k) (h : Pick.origin d k ∉ S.1)
    (x : Fin (d+k) → V) (I : Option (Set V)) :
    Marked I (S.split x).2 ↔ Marked I x := by
  rcases I with _ | I
  · exact Iff.rfl
  have hk : 0 < k := by
    by_contra! hk
    have h1 : #S.1 = Fintype.card (Fin (d+k)) := by rw [S.2, Fintype.card_fin]; omega
    exact h (by rw [(card_eq_iff_eq_univ _).mp h1]; exact mem_univ _)
  have h1 : (S.split x).2 ⟨0,hk⟩ = x (Pick.origin d k) := congrArg x (S.equiv_zero_of_notMem h hk)
  exact ⟨fun ⟨_,h2⟩ => ⟨by omega,h1 ▸ (show (S.split x).2 ⟨0,hk⟩ ∈ I from h2)⟩,
    fun ⟨_,h2⟩ => ⟨hk,h1.symm ▸ (show x (Pick.origin d k) ∈ I from h2)⟩⟩

/-- One of the two insertions, according to whether the mark is new or old. -/
def select (Λ : Scale V) (d : ℕ) [NeZero d] (t : Bool) (U : (Fin d → Slot V K) → ℝ)
    (Y : Matrix (Old (Slot V K) n) C ℝ) : Matrix (Full (Slot V K) d n) C ℝ :=
  Matrix.of (insertion (fine K Λ) (choose d t) fun q a => U q.2.1 * Y ⟨q.1,q.2.2⟩ a)

omit [Fintype V] in
theorem marked_put (J : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : Fin K) [NeZero d]
    (U : (Fin d → V) → ℝ) (G : Entry V → C → ℝ) :
    marked I (put Λ (kernel site m j U) (old site m J Λ j G)) =
      ∑ t : Bool, select Λ d t (tagged site m j (tag I t) U)
        (rows site m (Fin.val : Fin (J+1) → ℕ) Λ (tag I (!t)) j G) := by
  classical
  ext z a
  rw [marked, of_apply, put, of_apply, insertion, Fintype.sum_bool, Matrix.add_apply]
  simp only [select, of_apply, insertion, ← sum_add_distrib, choose, tag, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false]
  rw [ite_sum_zero]
  refine sum_congr rfl fun S _ => ?_
  have hf : Marked none (sites (S.split z.2).1) := trivial
  have ho : Marked none (sites (S.split z.2).2) := trivial
  by_cases h : Pick.origin d z.1.val ∈ S.1
  · have h1 : Marked I (sites (S.split z.2).1) ↔ Marked I (sites z.2) :=
      marked_fresh S h (sites z.2) I
    simp only [h, ite_true, not_true_eq_false, ite_false, add_zero, tagged, old]
    by_cases h2 : Marked I (sites z.2) <;> simp [h1,h2]
  · have h1 : Marked I (sites (S.split z.2).2) ↔ Marked I (sites z.2) :=
      marked_old S h (sites z.2) I
    simp only [h, ite_true, not_false_eq_true, ite_false, zero_add, tagged, old, rows, of_apply]
    by_cases h2 : Marked I (sites z.2) <;> simp [h1,h2,hf,ho]

/-- The marked insertion on the original rows as a sum of two lifted terms. -/
theorem cell_select (J : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : Fin K) [NeZero d]
    {U : (Fin d → V) → ℝ} {G F : Entry V → C → ℝ} (h : Adds U G F) :
    cellRows site m J Λ I j F =
      (transfer site m J (fun i : Fin (J+1) => d+i.val))ᵀ *
        ∑ t : Bool, select Λ d t (tagged site m j (tag I t) U)
          (transfer site m J (Fin.val : Fin (J+1) → ℕ) * cellRows site m J Λ (tag I (!t)) j G) := by
  simp only [← rows_old]
  exact ((congrArg ((transfer site m J (fun i : Fin (J+1) => d+i.val))ᵀ * ·)
    ((marked_put site m J Λ I j U G).symm.trans (put_eq site m J Λ I j h))).trans
      (rows_full site m J d Λ I j F h.1)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
