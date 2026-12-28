module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentOrient
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find

/-! Orientation counts for pinned segments. A piece carrying even
one pin has no orientation choice left. Every untouched piece still
contributes two choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair

open StatisticalMechanics.PhaseDiagram.XY.Current.Segment
open scoped Classical

variable {H : Type} {G : Diagram H}

structure Pin (G : Diagram H) where
  mark : H → Option Bool
  pair : ∀ h, mark (G.pair h) = mark h
  tip : ∀ h, G.pair h = h → mark h = none

namespace Pin

variable (S : Pin G)

def valid (f : H → Bool) : Prop :=
  (∀ h, f (G.rev h) = !(f h)) ∧
  (∀ h, G.pair h ≠ h → S.mark h = none → f (G.pair h) = !(f h)) ∧
  (∀ h b, S.mark h = some b → f h = b)

abbrev Solution := {f : H → Bool // S.valid f}

def touched (c : G.Piece) : Prop := ∃ h b, G.piece h = c ∧ S.mark h = some b

abbrev Free := {c : G.Piece // ¬S.touched c}

abbrev Used := {c : G.Piece // S.touched c}

theorem agree (f g : S.Solution) {i j : H} (he : G.piece i = G.piece j) :
    f.val i = g.val i ↔ f.val j = g.val j := by
  refine G.closed_on_piece (fun t => f.val t = g.val t) ?_ ?_ he
  · intro t ht
    rw [f.property.1,g.property.1,ht]
  intro t ht
  by_cases h : G.pair t = t
  · rwa [h]
  cases hs : S.mark t with
  | none => rw [f.property.2.1 t h hs,g.property.2.1 t h hs,ht]
  | some b =>
    have hp := (S.pair t).trans hs
    rw [f.property.2.2 _ b hp,g.property.2.2 _ b hp]

theorem fixed (f g : S.Solution) {i : H} (hi : S.touched (G.piece i)) : f.val i = g.val i := by
  obtain ⟨h,b,he,hs⟩ := hi
  exact (S.agree f g he).mp ((f.property.2.2 _ _ hs).trans (g.property.2.2 _ _ hs).symm)

def turn (f : S.Solution) (x : S.Free → Bool) : S.Solution := by
  let a (h : H) := if he : S.touched (G.piece h) then f.val h
    else if x ⟨G.piece h,he⟩ then !(f.val h) else f.val h
  refine ⟨a,?_,?_,?_⟩
  · intro h
    simp only [a,G.piece_rev,f.property.1]
    split <;> first | rfl | split <;> rfl
  · intro h hp hs
    simp only [a,G.piece_pair,f.property.2.1 h hp hs]
    split <;> first | rfl | split <;> rfl
  intro h b hb
  dsimp only [a]
  rw [dite_eq_left (show S.touched (G.piece h) from ⟨h,b,rfl,hb⟩)]
  exact f.property.2.2 h b hb

theorem turn_free (f : S.Solution) (x : S.Free → Bool) (c : S.Free) (h : H)
    (he : G.piece h = c.val) :
    (S.turn f x).val h = if x c then !(f.val h) else f.val h := by
  simp only [turn,he,dite_eq_right c.property]

def solve (f : S.Solution) (r : S.Free → H) (hr : ∀ c, G.piece (r c) = c.val) :
    S.Solution ≃ (S.Free → Bool) := by
  refine Equiv.ofBijective (fun g c => g.val (r c)) ⟨?_,?_⟩
  · intro g w he
    refine Subtype.ext (funext fun h => ?_)
    by_cases ht : S.touched (G.piece h)
    · exact S.fixed g w ht
    exact (S.agree g w (hr ⟨_,ht⟩)).mp (congrFun he ⟨_,ht⟩)
  intro x
  refine ⟨S.turn f (fun c => Bool.xor (x c) (f.val (r c))),funext fun c => ?_⟩
  change (S.turn f _).val (r c) = x c
  rw [S.turn_free _ _ c _ (hr c)]
  cases x c <;> cases f.val (r c) <;> rfl

variable [Fintype H]

theorem count (f : S.Solution) :
    Fintype.card S.Solution * 2 ^ Fintype.card S.Used = Fintype.card G.Orientation := by
  choose r hr using G.piece_surjective
  have he := Fintype.card_congr (S.solve f (fun c => r c.val) (fun _ => hr _))
  have hf := Fintype.card_congr (G.valuesEquiv r hr G.reference)
  have hg : Fintype.card S.Used + Fintype.card S.Free = Fintype.card G.Piece := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl S.touched)
  rw [he,hf,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,← pow_add,add_comm,hg]

theorem count_nat (f : S.Solution) :
    Nat.card S.Solution * 2 ^ Nat.card S.Used = Nat.card G.Orientation := by
  simpa only [Nat.card_eq_fintype_card] using S.count f

end Pin
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair
end

/-! On a strand traversed from a field endpoint, the direction is
constant until the next pin. At a pin both incident half-edges have
the prescribed sign, so the direction reverses. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Pin

open StatisticalMechanics.PhaseDiagram.XY.Current.Segment
open Function
open scoped Classical

namespace Walk

variable (σ : ℕ → Option Bool) {n L : ℕ} {b : Bool}

def present (i : ℕ) := σ i ≠ none

def alternate (L : ℕ) : Prop :=
  ∀ i j b, i < j → j < L → σ i = some b → σ j = some b →
    ∃ k, i < k ∧ k < j ∧ present σ k

def initial := if h : ∃ i, present σ i then !((σ (Nat.find h)).getD false) else false

def state (n : ℕ) := (σ (Nat.findGreatest (present σ) n)).getD (initial σ)

theorem after (he : σ n = some b) : state σ n = b := by
  have h : present σ n := by simp [present,he]
  rw [state,Nat.findGreatest_eq h,he]
  rfl

theorem straight (he : σ (n+1) = none) : state σ (n+1) = state σ n := by
  have h : ¬present σ (n+1) := by simp [present,he]
  rw [state,state,Nat.findGreatest_of_not h]

theorem before (h₀ : σ 0 = none) (ha : alternate σ L)
    (hn : n+1 < L) (he : σ (n+1) = some b) : state σ n = !b := by
  have hp : present σ (n+1) := by simp [present,he]
  by_cases hx : ∃ i, i ≤ n ∧ present σ i
  · obtain ⟨i,hi,hx⟩ := hx
    let t := Nat.findGreatest (present σ) n
    have ht : present σ t := Nat.findGreatest_spec hi hx
    have ht' : t ≤ n := Nat.findGreatest_le _
    have hne : σ t ≠ some b := by
      intro hs
      obtain ⟨k,hk,hk',hk''⟩ := ha t (n+1) b (by omega) hn hs he
      exact Nat.findGreatest_is_greatest hk (by omega) hk''
    have hf : σ t = some (!b) := by
      unfold present at ht
      cases e : σ t with
      | none => exact (ht e).elim
      | some c => cases b <;> cases c <;> simp_all
    rw [state,show σ (Nat.findGreatest (present σ) n) = some (!b) from hf]
    rfl
  have hh : ∃ i, present σ i := ⟨n+1,hp⟩
  have hi : Nat.find hh = n+1 := le_antisymm (Nat.find_min' hh hp)
    (by by_contra h; exact hx ⟨Nat.find hh,by omega,Nat.find_spec hh⟩)
  have hg : Nat.findGreatest (present σ) n = 0 :=
    Nat.findGreatest_eq_zero_iff.mpr fun k _ hk hv => hx ⟨k,hk,hv⟩
  rw [state,hg,h₀,initial,dite_eq_left hh,hi,he]
  rfl

end Walk

variable {H : Type} [Fintype H] {G : Diagram H} (S : Pin G) (x : G.Tip)

def stream (i : ℕ) := S.mark (G.step^[i] x.val)

omit [Fintype H] in
theorem stream_zero : S.stream x 0 = none := S.tip x.val x.property

def departs (h : H) := ∃ i, i < G.length x ∧ G.step^[i] x.val = h

theorem before_return {i j : ℕ} (hi : i < G.length x) (hj : j < G.length x)
    (he : G.step^[i] x.val = G.step^[j] x.val) : i = j := by
  have ht (k l : ℕ) (hl : l < G.length x) (hkl : k < l)
      (h : G.step^[k] x.val = G.step^[l] x.val) : False := by
    have hz : G.step^[l-k] x.val = x.val := by
      apply G.step.injective.iterate k
      rw [← iterate_add_apply,Nat.add_sub_of_le hkl.le,h]
    exact G.interior x (Nat.sub_pos_of_lt hkl) (by omega) (by rw [hz,x.property])
  exact le_antisymm (le_of_not_gt (fun h => ht _ _ hi h he.symm))
    (le_of_not_gt (fun h => ht _ _ hj h he))

theorem depart_rev {i : ℕ} (hi : i < G.length x) :
    ¬departs x (G.rev (G.step^[i] x.val)) := by
  rintro ⟨j,hj,he⟩
  have ht := G.prefix_value G.reference x hj
  rw [he,G.reference.property.1,G.prefix_value _ _ hi] at ht
  cases h : G.reference.val x.val <;> simp [h] at ht

def along (h : H) :=
  if he : departs x h then Walk.state (S.stream x) he.choose else false

def direction (h : H) :=
  if departs x h then S.along x h else !(S.along x (G.rev h))

theorem along_step {i : ℕ} (hi : i < G.length x) :
    S.along x (G.step^[i] x.val) = Walk.state (S.stream x) i := by
  let he : departs x (G.step^[i] x.val) := ⟨i,hi,rfl⟩
  rw [along,dite_eq_left he]
  exact congrArg _ (before_return x he.choose_spec.1 hi he.choose_spec.2)

theorem forward {i : ℕ} (hi : i < G.length x) :
    S.direction x (G.step^[i] x.val) = Walk.state (S.stream x) i := by
  rw [direction,ite_eq_left (show departs x _ from ⟨i,hi,rfl⟩),along_step _ _ hi]

theorem backward {i : ℕ} (hi : i < G.length x) :
    S.direction x (G.rev (G.step^[i] x.val)) = !(Walk.state (S.stream x) i) := by
  rw [direction,ite_eq_right (depart_rev x hi),G.rev_invol,along_step _ _ hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Pin
end

/-! Construct a compatible assignment on every open piece carrying
pins, independently of the orientation of the untouched pieces. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Pin

open StatisticalMechanics.PhaseDiagram.XY.Current.Segment
open Function
open scoped Classical

variable {H : Type} {G : Diagram H} (S : Pin G)

def localRule (f : H → Bool) (h : H) :=
  (S.mark h = none ∧ f (G.pair h) = !(f h)) ∨
  ∃ b, S.mark h = some b ∧ f h = b ∧ f (G.pair h) = b

theorem rule_flip {f : H → Bool} {h : H} (hr : S.localRule f (G.pair h)) :
    S.localRule f h := by
  rw [localRule,S.pair,G.pair_invol] at hr
  rcases hr with ⟨he,hf⟩|⟨b,hb,h₁,h₂⟩
  · exact .inl ⟨he,by rw [hf,Bool.not_not]⟩
  exact .inr ⟨b,hb,h₂,h₁⟩

variable [Fintype H] (x : G.Tip)

theorem rule_step (ha : Walk.alternate (S.stream x) (G.length x)) {i : ℕ}
    (hi : i+1 < G.length x) : S.localRule (S.direction x) (G.step^[i+1] x.val) := by
  have ht : G.pair (G.step^[i+1] x.val) = G.rev (G.step^[i] x.val) := by
    rw [iterate_succ_apply',G.step_apply,G.pair_invol]
  rw [localRule,ht,S.forward x hi,S.backward x (show i < G.length x by omega)]
  cases hs : S.stream x (i+1) with
  | none => exact .inl ⟨hs,by rw [Walk.straight _ hs]⟩
  | some b => exact .inr ⟨b,hs,Walk.after _ hs,by
      rw [Walk.before _ (S.stream_zero x) ha hi hs,Bool.not_not]⟩

theorem segment_rule (ha : Walk.alternate (S.stream x) (G.length x)) {h : H}
    (he : G.piece h = G.piece x.val) (hp : G.pair h ≠ h) : S.localRule (S.direction x) h := by
  obtain ⟨i,hi,rfl|rfl⟩ := (G.piece_iff_along x h).mp he
  · cases i with
    | zero => exact (hp x.property).elim
    | succ i => exact S.rule_step x ha hi
  have ht : i+1 < G.length x := by
    by_contra hn
    have hb := (G.mate x).property
    rw [G.mate_val,show G.length x = i+1 by omega,iterate_succ_apply',G.step_apply,
      G.pair_invol] at hb
    exact hp hb.symm
  apply S.rule_flip
  simpa only [iterate_succ_apply',G.step_apply] using S.rule_step x ha ht

theorem segment_rev {h : H} (he : G.piece h = G.piece x.val) :
    S.direction x (G.rev h) = !(S.direction x h) := by
  obtain ⟨i,hi,rfl|rfl⟩ := (G.piece_iff_along x h).mp he
  · rw [S.forward x hi,S.backward x hi]
  rw [G.rev_invol,S.forward x hi,S.backward x hi,Bool.not_not]

/-- It suffices to verify alternation from one tip on each marked strand. -/
theorem exists_solution
    (ht : ∀ c : S.Used, ∃ x : G.Tip, G.piece x.val = c.val ∧
      Walk.alternate (S.stream x) (G.length x)) :
    Nonempty S.Solution := by
  choose r hr ha using ht
  let f (c : G.Piece) := if he : S.touched c then S.direction (r ⟨c,he⟩) else G.reference.val
  let g (h : H) := f (G.piece h) h
  have hs (h : H) (hp : G.pair h ≠ h) : S.localRule g h := by
    simp only [localRule,g,G.piece_pair]
    by_cases hd : S.touched (G.piece h)
    · simp only [f,hd,dite_true]
      exact S.segment_rule _ (ha ⟨_,hd⟩) (hr ⟨_,hd⟩).symm hp
    simp only [f,hd,dite_false]
    have he : S.mark h = none := by
      cases e : S.mark h with
      | none => rfl
      | some b => exact (hd ⟨h,b,rfl,e⟩).elim
    exact .inl ⟨he,G.reference.property.2 h hp⟩
  refine ⟨g,?_,?_,?_⟩
  · intro h
    simp only [g,G.piece_rev,f]
    split
    · next he => exact S.segment_rev _ (hr ⟨_,he⟩).symm
    exact G.reference.property.1 h
  · intro h hp hn
    rcases hs h hp with ⟨_,hh⟩|⟨b,hb,_,_⟩
    · exact hh
    rw [hn] at hb
    contradiction
  intro h b hb
  have hp : G.pair h ≠ h := fun he => by rw [S.tip _ he] at hb; contradiction
  rcases hs h hp with ⟨hn,_⟩|⟨c,hc,hh,_⟩
  · rw [hn] at hb
    contradiction
  exact hh.trans (Option.some.inj (hc.symm.trans hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Pin
end
