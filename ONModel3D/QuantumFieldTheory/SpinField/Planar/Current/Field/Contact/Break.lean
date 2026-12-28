module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Distinct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Marked

/-! Cut the marks and follow each exposed half-edge to the field.
The four ends reached this way are distinct. Their assignment to
strands is read from the pairing of the marked half-edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Segment
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open Score (End leaf tips mate up active)
open scoped Classical

set_option synthInstance.maxSize 1024

namespace Break

variable {H : Type} {G : Diagram H} (S : Pin G)

def part (h : H) := if S.mark h = none then G.pair h else h

theorem part_invol : Function.Involutive (part S) := by
  intro h
  by_cases he : S.mark h = none
  · simp only [part,he,S.pair,ite_true]
    exact G.pair_invol h
  simp [part,he]

def cut : Diagram H where
  rev := G.rev
  pair := (part_invol S).toPerm _
  rev_invol := G.rev_invol
  pair_invol := part_invol S
  rev_ne := G.rev_ne

theorem cut_pair (h : H) : (cut S).pair h = part S h := rfl

theorem awake (s : S.Solution) : (cut S).Fits s.val := by
  refine ⟨s.property.1,fun h hp => ?_⟩
  rw [cut_pair,part] at hp ⊢
  split at hp <;> rename_i he
  · rw [ite_eq_left he]
    exact s.property.2.1 h hp he
  exact (hp rfl).elim

theorem connection {D : Diagram H} (hr : ∀ h, (cut S).rev h = D.rev h)
    (hp : ∀ h, S.mark h = none → G.pair h = D.pair h)
    {x y : H} (he : (cut S).piece x = (cut S).piece y) :
    D.piece x = D.piece y := by
  refine ((cut S).closed_on_piece (fun h => D.piece h = D.piece y) ?_ ?_ he).mpr rfl
  · intro h hh
    rw [hr,D.piece_rev,hh]
  intro h hh
  rw [cut_pair,part]
  split
  · rw [hp _ ‹_›,D.piece_pair,hh]
  exact hh

variable [Fintype H]

def port (h : H) (hh : S.mark h = some false) : (cut S).Tip :=
  ⟨h,by rw [cut_pair,part,hh]; rfl⟩

def arrival (h : H) (hh : S.mark h = some false) :=
  ((cut S).mate (port S h hh)).val

theorem arrive {h : H} (hh : S.mark h = some false) :
    (cut S).piece (arrival S h hh) = (cut S).piece h := (cut S).piece_mate (port S h hh)

theorem distinct {h u : H} (hh : S.mark h = some false) (hu : S.mark u = some false)
    (he : arrival S h hh = arrival S u hu) : h = u :=
  congrArg Subtype.val ((cut S).mate_invol.injective (Subtype.ext he))

theorem field (hs : S.same false) (s : S.Solution) {h : H}
    (hh : S.mark h = some false) :
    G.pair (arrival S h hh) = arrival S h hh := by
  let f : (cut S).Orientation := ⟨s.val,awake S s⟩
  have he : s.val (arrival S h hh) = !(s.val h) := (cut S).mate_value f (port S h hh)
  rw [s.property.2.2 _ _ hh] at he
  have hn : S.mark (arrival S h hh) = none := by
    cases h' : S.mark (arrival S h hh) with
    | none => rfl
    | some b =>
      rw [s.property.2.2 _ _ h',hs _ _ h'] at he
      contradiction
  have ht : (cut S).pair (arrival S h hh) = arrival S h hh :=
    ((cut S).mate (port S h hh)).property
  rwa [cut_pair,part,ite_eq_left hn] at ht

end Break

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} {k : V → ℕ}
  (t : Marked R n k)

theorem away (h : Half n) (hh : (pin up t.2).mark h = none) :
    (diagram t.1).pair h = (diagram (exchange t).1).pair h := by
  change stitch _ _ = stitch _ _
  cases hv : place R h with
  | none => rw [stitch_none _ hv,stitch_none _ hv]
  | some x =>
    let z : At R n x := ⟨h,hv⟩
    change flag up t.2 z.val = none at hh
    rw [flag_at] at hh
    by_cases hz : z ∈ Set.range (t.2 x).val
    · rw [ite_eq_left hz] at hh
      contradiction
    change stitch _ z.val = stitch _ z.val
    rw [stitch_at,stitch_at]
    exact congrArg Subtype.val (Local.joined_else (t.2 x) hz).symm

def moved (i : LabelIndex k) (a : Bool) : LabelIndex k :=
  ⟨i.1,(Local.transpose (k i.1) (i.2,a)).1⟩

theorem after (i : LabelIndex k) (a : Bool) :
    (diagram (exchange t).1).piece (half t.2 i a) = seen (exchange t).2 (moved i a) := by
  let r := Local.transpose (k i.1) (i.2,a)
  have he : half (exchange t).2 (moved i a) r.2 = half t.2 i a :=
    congrArg Subtype.val (Local.old_point (t.2 i.1) (i.2,a))
  rw [← he,piece_half]

variable [Fintype V] [Fintype E]

def landing (i : LabelIndex k) (a : Bool) :=
  Break.arrival (pin up t.2) (half t.2 i a) (mark_half up t.2 i a)

theorem landing_ne (i : LabelIndex k) : landing t i false ≠ landing t i true := by
  intro he
  have h : half t.2 i false = half t.2 i true :=
    Break.distinct (pin up t.2) _ _ he
  have ht : (i.2,false) = (i.2,true) := (t.2 i.1).val.injective (Subtype.ext h)
  exact Bool.false_ne_true (congrArg Prod.snd ht)

theorem landing_end (s : (pin up t.2).Solution) (i : LabelIndex k) (a : Bool) :
    ∃ b : End n, leaf b = landing t i a ∧
      (diagram t.1).piece (leaf b) = seen t.2 i ∧
      (diagram (exchange t).1).piece (leaf b) = seen (exchange t).2 (moved i a) := by
  have he := Break.field (pin up t.2) (same_sign t.2 (d := true) (fun _ => rfl)) s
    (mark_half up t.2 i a)
  obtain ⟨b,hb⟩ := Score.none_leaf ((tip_iff t.1 _).mp he)
  refine ⟨b,hb,?_⟩
  have h := Break.arrive (pin up t.2) (mark_half up t.2 i a)
  rw [hb]
  exact ⟨(Break.connection _ (D := diagram t.1) (fun _ => rfl)
    (fun _ _ => rfl) h).trans (piece_half _ _ _),
    (Break.connection _ (D := diagram (exchange t).1) (fun _ => rfl) (away t) h).trans (after t i a)⟩

theorem separate (s : (pin up t.2).Solution)
    (hk : ∀ i : LabelIndex k, k i.1 = 2)
    {a b : End n} (ha : active (pin up t.2) a) (hb : b ≠ a)
    (he : (diagram t.1).piece (leaf a) = (diagram t.1).piece (leaf b)) :
    active (pin up (exchange t).2) a ∧ active (pin up (exchange t).2) b ∧
      (diagram (exchange t).1).piece (leaf a) ≠ (diagram (exchange t).1).piece (leaf b) := by
  obtain ⟨i,hi⟩ := (touched_iff up t.2 _).mp ha
  obtain ⟨x,hx,h₁,h₂⟩ := landing_end t s i false
  obtain ⟨y,hy,h₃,h₄⟩ := landing_end t s i true
  have hn : x ≠ y := fun h => landing_ne t i (hx.symm.trans ((congrArg leaf h).trans hy))
  have hx' := (Score.leaf_eq t.1 a x).mp (h₁.trans hi)
  have hy' := (Score.leaf_eq t.1 a y).mp (h₃.trans hi)
  have hb' : b = mate t.1 a := ((Score.leaf_eq t.1 a b).mp he.symm).resolve_left hb
  rw [← hb'] at hx' hy'
  have hm : moved i false ≠ moved i true := fun h =>
    Local.different _ (hk i) i.2 (eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨s'⟩ := retained (t := t) s
  have hs := distinct_of_solution (exchange t).2 (b := up) (d := true) (fun _ => rfl) s'
  have ht := (hs.2.ne hm)
  rw [← h₂,← h₄] at ht
  have hX : active (pin up (exchange t).2) x :=
    (touched_iff up (exchange t).2 _).mpr ⟨_,h₂.symm⟩
  have hY : active (pin up (exchange t).2) y :=
    (touched_iff up (exchange t).2 _).mpr ⟨_,h₄.symm⟩
  rcases hx' with hx'|hx' <;> rcases hy' with hy'|hy'
  · exact (hn (hx'.trans hy'.symm)).elim
  · rw [← hx',← hy']
    exact ⟨hX,hY,ht⟩
  · rw [← hx',← hy']
    exact ⟨hY,hX,Ne.symm ht⟩
  exact (hn (hx'.trans hy'.symm)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact
end
