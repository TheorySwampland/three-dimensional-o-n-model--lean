module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentFlip
import Mathlib.Tactic.Choose

/-! Existence of a compatible orientation after opening the marked vertices.
Start at a tip on an open segment, and anywhere on a closed loop. Follow
the alternating walk only up to its first unpaired arrival. As in the
alternating-orbit argument of Robert D. Barish, Kasteleyn `Plane/Matching.lean`
L60–88 (85d71d0499d47f3da2af9e754deeb39003bbf13f, Apache-2.0), a half-edge
and its reverse cannot both be departures on this walk. Here the hypothesis
that the pairing has no fixed points is used only along the traversed part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram

open Function
open scoped Classical

variable {H : Type} (G : Diagram H)

/-- No tip is encountered in the first `n` arrivals. -/
def Pass (x : H) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n → G.pair (G.step^[i] x) ≠ G.step^[i] x

theorem pass_drop (x : H) {m n : ℕ} (h : G.Pass x n) (hm : m ≤ n) :
    G.Pass (G.step^[m] x) (n-m) := by
  intro i hi hi'
  rw [← iterate_add_apply]
  exact h _ (by omega) (by omega)

theorem pass_ne_reverse (x : H) {n : ℕ} (h : G.Pass x n) : G.step^[n] x ≠ G.rev x := by
  intro he
  have hr (i : ℕ) (hi : i ≤ n) : G.step^[i+1] x = G.pair (G.step^[n-i] x) := by
    have hh := G.retrace_prefix x hi
    rw [he] at hh
    exact hh
  have hm := hr (n/2) (by omega)
  by_cases hp : n % 2 = 0
  · rw [show n-n/2 = n/2 by omega,iterate_succ_apply',G.step_apply] at hm
    exact G.rev_ne _ (G.pair.injective hm)
  · rw [show n-n/2 = n/2+1 by omega] at hm
    exact h _ (by omega) (by omega) hm.symm

def Ahead (x h : H) : Prop := ∃ n, G.Pass x n ∧ G.step^[n] x = h

theorem ahead_disjoint (x h : H) (ha : G.Ahead x h) : ¬G.Ahead x (G.rev h) := by
  rintro ⟨n,hn,en⟩
  obtain ⟨m,hm,em⟩ := ha
  rcases le_total m n with le | le
  · apply G.pass_ne_reverse _ (G.pass_drop x hn le)
    rw [← iterate_add_apply,Nat.sub_add_cancel le,em,en]
  · apply G.pass_ne_reverse _ (G.pass_drop x hm le)
    rw [← iterate_add_apply,Nat.sub_add_cancel le,em,en,G.rev_invol]

theorem ahead_next (x h : H) (ha : G.Ahead x (G.rev h)) (hp : G.pair h ≠ h) :
    G.Ahead x (G.pair h) := by
  obtain ⟨n,hn,he⟩ := ha
  have hs : G.step^[n+1] x = G.pair h := by
    rw [iterate_succ_apply',he,G.step_apply,G.rev_invol]
  refine ⟨n+1,?_,hs⟩
  intro i hi hle
  rcases eq_or_lt_of_le hle with rfl | hl
  · rw [hs]
    exact fun e => hp (G.pair.injective e)
  · exact hn _ hi (by omega)

/-- On a piece with tips, start the walk at a tip. -/
def Start (x : H) : Prop :=
  ∀ h, G.piece h = G.piece x → G.pair h = h → G.pair x = x

theorem exists_start (c : G.Piece) : ∃ x, G.piece x = c ∧ G.Start x := by
  by_cases he : ∃ x, G.piece x = c ∧ G.pair x = x
  · obtain ⟨x,hx,hp⟩ := he
    exact ⟨x,hx,fun _ _ _ => hp⟩
  · obtain ⟨x,hx⟩ := G.piece_surjective c
    exact ⟨x,hx,fun h hh hp => (he ⟨h,hh.trans hx,hp⟩).elim⟩

variable [Finite H]

theorem ahead_prev (x : H) (hx : G.Start x) (h : H) (ha : G.Ahead x h) (hp : G.pair h ≠ h) :
    G.Ahead x (G.rev (G.pair h)) := by
  obtain ⟨n,hn,rfl⟩ := ha
  cases n with
  | zero =>
    let k := minimalPeriod G.step x
    have hk : 0 < k := minimalPeriod_pos_of_mem_periodicPts (G.step.injective.mem_periodicPts x)
    have hs : G.step (G.step^[k-1] x) = x := by
      rw [← iterate_succ_apply' G.step (k - 1) x,show (k - 1).succ = k by omega]
      exact iterate_minimalPeriod
    refine ⟨k-1,fun i _ _ hi => hp (hx _ (G.piece_iterate x i) hi),?_⟩
    calc
      _ = G.rev (G.pair (G.step (G.step^[k-1] x))) := by
        rw [G.step_apply,G.pair_invol,G.rev_invol]
      _ = _ := by rw [hs,iterate_zero_apply]
  | succ n =>
    refine ⟨n,fun i hi hle => hn i hi (by omega),?_⟩
    rw [iterate_succ_apply',G.step_apply,G.pair_invol,G.rev_invol]

theorem ahead_or_reverse (x : H) (hx : G.Start x) (h : H) (hc : G.piece h = G.piece x) :
    G.Ahead x h ∨ G.Ahead x (G.rev h) := by
  let P := fun k => G.Ahead x k ∨ G.Ahead x (G.rev k)
  have hr (k) (hk : P k) : P (G.rev k) := by
    unfold P
    rw [G.rev_invol]
    exact Or.symm hk
  have hp (k) (hk : P k) : P (G.pair k) := by
    by_cases he : G.pair k = k
    · rwa [he]
    rcases hk with ha | ha
    · exact Or.inr (G.ahead_prev x hx k ha he)
    · exact Or.inl (G.ahead_next x k ha he)
  exact (G.closed_on_piece P hr hp hc).mpr (Or.inl ⟨0,fun _ hi hle => by omega,rfl⟩)

theorem ahead_rev_iff (x : H) (hx : G.Start x) (h : H) (hc : G.piece h = G.piece x) :
    G.Ahead x (G.rev h) ↔ ¬G.Ahead x h :=
  ⟨fun hr ha => G.ahead_disjoint x h ha hr, (G.ahead_or_reverse x hx h hc).resolve_left⟩

theorem ahead_pair_iff (x : H) (hx : G.Start x) (h : H) (hc : G.piece h = G.piece x)
    (hp : G.pair h ≠ h) : G.Ahead x (G.pair h) ↔ ¬G.Ahead x h :=
  ⟨fun a b => G.ahead_disjoint x (G.pair h) a (G.ahead_prev x hx h b hp),
    fun b => G.ahead_next x h ((G.ahead_rev_iff x hx h hc).mpr b) hp⟩

theorem exists_orientation : Nonempty G.Orientation := by
  choose r hr hs using G.exists_start
  refine ⟨fun h => decide (G.Ahead (r (G.piece h)) h),?_,?_⟩
  · intro h
    simp only [G.piece_rev,G.ahead_rev_iff _ (hs (G.piece h)) h (hr _).symm,decide_not]
  · intro h hh
    simp only [G.piece_pair,G.ahead_pair_iff _ (hs (G.piece h)) h (hr _).symm hh,decide_not]

def reference : G.Orientation := Classical.choice G.exists_orientation

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram
end
