module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Rank

/-! Identify the two local descriptions of a marked coefficient.
Reading a field means summing compatible pinned orientations and
dividing by the unmarked orientation count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {k : V → ℕ} (b : V → Bool) (e : Marks (At R n) P k)

theorem in_range_iff (x : V) (t : At R n x) :
    (P x).val t ∈ Set.range (e x).val ↔ t ∈ Set.range (e x).val := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(reverse (k x)).val j,by rw [← (e x).property,hj,(P x).property.1]⟩
  rintro ⟨j,rfl⟩
  exact ⟨(reverse (k x)).val j,((e x).property j).symm⟩

def flag (h : Half n) :=
  if he : ∃ x, place R h = some x then
    if (⟨h,he.choose_spec⟩ : At R n he.choose) ∈ Set.range (e he.choose).val
      then some (!(b he.choose)) else none
  else none

theorem flag_at {x : V} (t : At R n x) :
    flag b e t.val = if t ∈ Set.range (e x).val then some (!(b x)) else none := by
  let he : ∃ y, place R t.val = some y := ⟨x,t.property⟩
  rw [flag,dite_eq_left he]
  have hu (y : V) (hy : place R t.val = some y) :
      (if (⟨t.val,hy⟩ : At R n y) ∈ Set.range (e y).val then some (!(b y)) else none) =
      (if t ∈ Set.range (e x).val then some (!(b x)) else none) := by
    have hc : y = x := Option.some.inj (hy.symm.trans t.property)
    subst y
    rfl
  exact hu _ _

def pin : Pin (diagram P) where
  mark := flag b e
  pair h := by
    cases hh : place R h with
    | none => exact congrArg _ (stitch_none P hh)
    | some x =>
      let t : At R n x := ⟨h,hh⟩
      change flag b e (stitch P t.val) = flag b e t.val
      rw [stitch_at,flag_at,flag_at]
      simp only [in_range_iff e]
  tip h hp := by simp [flag,(tip_iff P _).mp hp]

theorem pinned_iff (a : Bits n) :
    (pin b e).valid (orient a) ↔ legal (At R n) k (pointing R a) b P e := by
  constructor
  · intro h x
    constructor
    · intro j
      apply h.2.2 ((e x).val j).val
      change flag b e ((e x).val j).val = some (!(b x))
      rw [flag_at,ite_eq_left (Set.mem_range_self _)]
    intro t ht
    have hn : (pin b e).mark t.val = none := by
      change flag b e t.val = none
      rw [flag_at,ite_eq_right ht]
    have he := h.2.1 t.val (stitch_ne P t) hn
    change orient a (stitch P t.val) = _ at he
    rw [stitch_at] at he
    exact he
  intro h
  refine ⟨orient_other _,?_,?_⟩
  · intro u hu hf
    cases hh : place R u with
    | none => exact (hu (stitch_none P hh)).elim
    | some x =>
      let t : At R n x := ⟨u,hh⟩
      change flag b e t.val = none at hf
      rw [flag_at] at hf
      have hn : t ∉ Set.range (e x).val := by
        intro hm
        rw [ite_eq_left hm] at hf
        contradiction
      change orient a (stitch P t.val) = _
      rw [stitch_at]
      exact (h x).2 _ hn
  intro u d hd
  change flag b e u = some d at hd
  cases hh : place R u with
  | none => simp [flag,hh] at hd
  | some x =>
    let t : At R n x := ⟨u,hh⟩
    change flag b e t.val = some d at hd
    rw [flag_at] at hd
    split at hd
    · next ht =>
      obtain ⟨j,hj⟩ := ht
      change pointing R a x t = d
      rw [← hj]
      exact ((h x).1 j).trans (Option.some.inj hd)
    contradiction

def pinned :
    {a : Bits n // legal (At R n) k (pointing R a) b P e} ≃ (pin b e).Solution := by
  have hr (f : (pin b e).Solution) :
      orient (n := n) (fun i => f.val (i,true)) = f.val := by
    funext h
    obtain ⟨i,d⟩ := h
    cases d
    · exact (f.property.1 (i,true)).symm
    rfl
  exact ⟨fun a => ⟨orient a.val,(pinned_iff b e _).mpr a.property⟩,
    fun f => ⟨fun i => f.val (i,true),(pinned_iff b e _).mp (by rw [hr f]; exact f.property)⟩,
    fun _ => rfl,fun f => Subtype.ext (hr f)⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem pinned_count : positions R n k b P e = Fintype.card (pin b e).Solution := by
  rw [positions,← Fintype.card_congr (pinned b e),Fintype.card_subtype,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem exact_count (f : (pin b e).Solution) :
    positions R n k b P e * 2 ^ Fintype.card (pin b e).Used = dimension P := by
  rw [pinned_count,dimension]
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  exact_mod_cast (pin b e).count_nat f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end

/-! Each marked segment touches one piece of the original diagram.
The lower estimate counts every admissible assignment before summing
over positions. Repeated strands can only increase this count. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {k : V → ℕ} (b : V → Bool) (e : Marks (At R n) P k)

abbrev LabelIndex (k : V → ℕ) := Σ x, Fin (k x)

def half (i : LabelIndex k) (s : Bool) : Half n := ((e i.1).val (i.2,s)).val

theorem place_half (i : LabelIndex k) (d : Bool) : place R (half e i d) = some i.1 :=
  ((e i.1).val (i.2,d)).property

theorem mate_half (i : LabelIndex k) (s : Bool) :
    (diagram P).pair (half e i s) = half e i (!s) := by
  change stitch P ((e i.1).val (i.2,s)).val = _
  rw [stitch_at,(e i.1).property]
  rfl

theorem mark_half (i : LabelIndex k) (s : Bool) :
    (pin b e).mark (half e i s) = some (!(b i.1)) := by
  change flag b e ((e i.1).val (i.2,s)).val = _
  rw [flag_at,ite_eq_left (Set.mem_range_self _)]

theorem flag_some {h : Half n} {c : Bool} (hc : (pin b e).mark h = some c) :
    ∃ i : LabelIndex k, ∃ s, h = half e i s ∧ c = !(b i.1) := by
  change flag b e h = _ at hc
  cases he : place R h with
  | none => simp [flag,he] at hc
  | some x =>
    let t : At R n x := ⟨h,he⟩
    change flag b e t.val = _ at hc
    rw [flag_at] at hc
    split at hc
    · next hx =>
      obtain ⟨⟨i,s⟩,hi⟩ := hx
      exact ⟨⟨x,i⟩,s,congrArg Subtype.val hi.symm,(Option.some.inj hc).symm⟩
    contradiction

def seen (i : LabelIndex k) : (diagram P).Piece := (diagram P).piece (half e i false)

theorem piece_half (i : LabelIndex k) (s : Bool) :
    (diagram P).piece (half e i s) = seen e i := by
  cases s
  · rfl
  exact (congrArg _ (mate_half e i false).symm).trans ((diagram P).piece_pair _)

theorem touched_iff (c : (diagram P).Piece) :
    (pin b e).touched c ↔ ∃ i, seen e i = c := by
  constructor
  · rintro ⟨h,d,he,hd⟩
    obtain ⟨i,s,rfl,_⟩ := flag_some b e hd
    exact ⟨i,(piece_half e i s).symm.trans he⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,_,rfl,mark_half b e i false⟩

def image (i : LabelIndex k) : (pin b e).Used :=
  ⟨seen e i,(touched_iff b e _).mpr ⟨i,rfl⟩⟩

theorem image_surjective : Function.Surjective (image b e) := by
  intro c
  obtain ⟨i,hi⟩ := (touched_iff b e _).mp c.property
  exact ⟨i,Subtype.ext hi⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
theorem used_le : Fintype.card (pin b e).Used ≤ ∑ x, k x :=
  (Fintype.card_le_of_surjective _ (image_surjective b e)).trans_eq
    (by simp [LabelIndex,Fintype.card_sigma])

theorem count_le (hf : Nonempty (pin b e).Solution) :
    dimension P ≤ positions R n k b P e * 2 ^ (∑ x, k x) := by
  obtain ⟨f⟩ := hf
  rw [← exact_count b e f,pinned_count]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (used_le b e)) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end

/-! Transfer the order of the local segment choices to the walk
from the canonical tip of each marked strand. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Trace (Strand root openPiece root_piece rank occurrence rank_eq)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {k : V → ℕ} (b : V → Bool) (e : Marks (At R n) P k)

def indexRank (i : LabelIndex k) :=
  if hu : openPiece (diagram P) (seen e i)
  then rank (root ⟨seen e i,hu⟩) (half e i false) else 0

theorem index_eq (i : LabelIndex k) (c : Strand (diagram P)) (hc : seen e i = c.val) :
    indexRank e i = rank (root c) (half e i false) := by
  have hu : openPiece (diagram P) (seen e i) := hc.symm ▸ c.property
  rw [indexRank,dite_eq_left hu]
  have he : (⟨seen e i,hu⟩ : Strand (diagram P)) = c := Subtype.ext hc
  rw [he]

theorem index_occurs (i : LabelIndex k) (c : Strand (diagram P)) (hc : seen e i = c.val) :
    occurrence (root c) (half e i false) (indexRank e i) := by
  rw [index_eq e i c hc]
  exact Trace.rank_occurrence _ (hc.trans (root_piece c).symm)
    (stitch_ne P ((e i.1).val (i.2,false)))

theorem index_mark (i : LabelIndex k) (c : Strand (diagram P)) (hc : seen e i = c.val) :
    (pin b e).stream (root c) (indexRank e i) = some (!(b i.1)) := by
  rw [index_eq e i c hc]
  exact (Trace.mark_at _ (pin b e) (hc.trans (root_piece c).symm)
    (stitch_ne P ((e i.1).val (i.2,false)))).trans (mark_half b e i false)

theorem index_of_stream (c : Strand (diagram P)) {m : ℕ} {d : Bool}
    (hm : m < (diagram P).length (root c))
    (hd : (pin b e).stream (root c) m = some d) :
    ∃ i, seen e i = c.val ∧ indexRank e i = m ∧ d = !(b i.1) := by
  have hm' : 0 < m := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Pin.stream_zero] at hd
    contradiction
  obtain ⟨i,s,hs,he⟩ := flag_some b e hd
  have hc : seen e i = c.val := by
    rw [← piece_half e i s,← hs,(diagram P).piece_iterate,root_piece]
  refine ⟨i,hc,?_,he⟩
  rw [index_eq e i c hc]
  refine rank_eq _ ⟨hm',hm,?_⟩
  cases s
  · exact .inl hs
  exact .inr (hs.trans (mate_half e i false).symm)

def ordered : Prop :=
  (∀ i, openPiece (diagram P) (seen e i)) ∧
  ∀ i j, seen e i = seen e j → b i.1 = b j.1 → indexRank e i < indexRank e j →
    ∃ l, seen e l = seen e i ∧ indexRank e i < indexRank e l ∧ indexRank e l < indexRank e j

theorem ordered_solution (hs : ordered b e) : Nonempty (pin b e).Solution := by
  refine Pin.exists_solution _ fun z => ?_
  obtain ⟨u,hu⟩ := (touched_iff b e _).mp z.property
  let c : Strand (diagram P) := ⟨_,hs.1 u⟩
  refine ⟨root c,(root_piece c).trans hu,?_⟩
  intro i j d hij hj hi' hj'
  obtain ⟨v,hv,he,hb⟩ := index_of_stream b e c (hij.trans hj) hi'
  obtain ⟨w,hw,hf,hc⟩ := index_of_stream b e c hj hj'
  have h : b v.1 = b w.1 := by
    have h' := hb.symm.trans hc
    exact Bool.not_inj h'
  obtain ⟨l,hl,h₁,h₂⟩ := hs.2 v w (hv.trans hw.symm) h (by rwa [he,hf])
  rw [he] at h₁
  rw [hf] at h₂
  refine ⟨indexRank e l,h₁,h₂,?_⟩
  rw [Pin.Walk.present,index_mark b e l c (hl.trans hv)]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
