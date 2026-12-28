module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Read

/-! Equal signs can occur only on distinct open strands. The signed
sum over a piece vanishes by edge reversal. Local pairs cancel except
for the pins, so the number of marked half-edges cannot exceed the
number of tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Pin

open StatisticalMechanics.PhaseDiagram.XY.Current.Segment
open Trace (openPiece)
open scoped Classical

variable {H : Type} [Fintype H] {G : Diagram H} (S : Pin G) (b : Bool)

def same : Prop := ∀ h c, S.mark h = some c → c = b

def support (c : G.Piece) := Finset.univ.filter fun h => G.piece h = c ∧ S.mark h ≠ none

def ends (G : Diagram H) (c : G.Piece) := Finset.univ.filter fun h => G.piece h = c ∧ G.pair h = h

private def value (c : G.Piece) (f : S.Solution) (h : H) : ℤ :=
  if G.piece h = c then if f.val h = b then 1 else -1 else 0

omit [Fintype H] in
private theorem opposite (c : G.Piece) (f : S.Solution) (h : H) :
    S.value b c f (G.rev h) = - S.value b c f h := by
  simp only [value,G.piece_rev,f.property.1]
  by_cases e : G.piece h = c
  · cases b <;> cases hf : f.val h <;> simp [e]
  simp [e]

private theorem value_zero (c : G.Piece) (f : S.Solution) : ∑ h, S.value b c f h = 0 := by
  have he := Equiv.sum_comp G.rev (S.value b c f)
  simp only [S.opposite b,Finset.sum_neg_distrib] at he
  omega

private theorem local_le (hs : S.same b) (f : S.Solution) (c : G.Piece) (h : H) :
    (if h ∈ S.support c then (2:ℤ) else 0) ≤ S.value b c f h + S.value b c f (G.pair h) +
      (if h ∈ ends G c then 2 else 0) := by
  by_cases hc : G.piece h = c
  · by_cases hp : G.pair h = h
    · have hn := S.tip h hp
      simp [value,support,ends,hc,hn,hp]
      split <;> norm_num
    cases hq : S.mark h with
    | none =>
      have he := f.property.2.1 h hp hq
      cases b <;> cases hh : f.val h <;> simp [support,ends,value,hp,hc,hq,he,hh]
    | some d =>
      obtain rfl := hs h _ hq
      have h₁ := f.property.2.2 h _ hq
      have h₂ := f.property.2.2 _ _ ((S.pair h).trans hq)
      simp [support,ends,value,hp,hc,hq,h₁,h₂]
  simp [support,ends,value,hc]

theorem support_le (hs : S.same b) (f : S.Solution) (c : G.Piece) :
    (S.support c).card ≤ (ends G c).card := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun h _ => S.local_le b hs f c h)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp G.pair,
    S.value_zero] at h
  simp only [zero_add,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at h
  omega

theorem pair_support (h : H) (hm : S.mark h ≠ none) :
    h ∈ S.support (G.piece h) ∧ G.pair h ∈ S.support (G.piece h) := by
  simp [support,S.pair,hm]

theorem open_of_member (hs : S.same b) (f : S.Solution) {c : G.Piece} {h : H}
    (hm : h ∈ S.support c) : openPiece G c := by
  have ht := (Finset.card_pos.mpr ⟨h,hm⟩).trans_le (S.support_le b hs f c)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ht
  obtain ⟨_,he,hp⟩ := Finset.mem_filter.mp hx
  exact ⟨⟨x,hp⟩,he⟩

theorem ends_le {c : G.Piece} (hc : openPiece G c) : (ends G c).card ≤ 2 := by
  obtain ⟨x,rfl⟩ := hc
  have ht : ends G (G.piece x.val) ⊆ {x.val,(G.mate x).val} := by
    intro h hh
    obtain ⟨_,he,hp⟩ := Finset.mem_filter.mp hh
    rcases (G.tip_piece_iff x ⟨h,hp⟩).mp he with h₁|h₁
    · exact Finset.mem_insert.mpr (.inl (congrArg Subtype.val h₁))
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h₁)))
  exact (Finset.card_le_card ht).trans (Finset.card_le_two)

theorem unique_pin (hs : S.same b) (f : S.Solution) {h : H} (hm : S.mark h ≠ none)
    {u : H} (hu : u ∈ S.support (G.piece h)) : u = h ∨ u = G.pair h := by
  have hp : h ≠ G.pair h := fun he => hm (S.tip h he.symm)
  obtain ⟨h₁,h₂⟩ := S.pair_support h hm
  have ht : ({h,G.pair h} : Finset H) ⊆ S.support (G.piece h) := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h₁ h₂
  have hc := S.support_le b hs f (G.piece h)
  have he := Finset.eq_of_subset_of_card_le ht (by
    rw [Finset.card_pair hp]
    exact hc.trans (ends_le (S.open_of_member b hs f h₁)))
  rwa [← he,Finset.mem_insert,Finset.mem_singleton] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Pin
end

/-! A pure-sign coefficient on one layer counts choices of different
open strands exactly, on every fixed unoriented diagram. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Trace (openPiece)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {k : V → ℕ} (e : Marks (At R n) P k)

def distinct := (∀ i, openPiece (diagram P) (seen e i)) ∧ Function.Injective (seen e)

theorem index_of_half {i j : LabelIndex k} {a b : Bool} (he : half e i a = half e j b) :
    i = j := by
  obtain ⟨x,u⟩ := i
  obtain ⟨y,v⟩ := j
  have hs : x = y := Option.some.inj (((place_half e ⟨x,u⟩ a).symm.trans
    (congrArg (place R) he)).trans (place_half e ⟨y,v⟩ b))
  subst y
  have h : (u,a) = (v,b) := (e x).val.injective (Subtype.ext he)
  exact congrArg (Sigma.mk x) (congrArg Prod.fst h)

theorem same_sign {b : V → Bool} {d : Bool} (hb : ∀ i : LabelIndex k, b i.1 = d) :
    (pin b e).same (!d) := by
  intro h c hc
  obtain ⟨i,_,_,hi⟩ := flag_some b e hc
  exact hi.trans (congrArg Bool.not (hb i))

variable [Fintype V] [Fintype E]

theorem distinct_of_solution {b : V → Bool} {d : Bool} (hb : ∀ i : LabelIndex k, b i.1 = d)
    (f : (pin b e).Solution) : distinct e := by
  let S := pin b e
  have ht (i : LabelIndex k) : S.mark (half e i false) ≠ none := by
    rw [show S = pin b e from rfl,mark_half]
    simp
  have hu (i : LabelIndex k) : half e i false ∈ S.support (seen e i) :=
    (S.pair_support _ (ht i)).1
  have hs := same_sign e hb
  refine ⟨fun i => S.open_of_member _ hs f (hu i),fun i j hij => ?_⟩
  have hj : half e i false ∈ S.support (seen e j) := hij ▸ hu i
  rcases S.unique_pin _ hs f (ht j) hj with hi|hi
  · exact index_of_half e hi
  rw [mate_half] at hi
  exact index_of_half e hi

theorem distinct_ordered (h : distinct e) (b : V → Bool) : ordered b e :=
  ⟨h.1,fun _ _ hij _ hlt => ((congrArg (indexRank e) (h.2 hij)).not_lt hlt).elim⟩

theorem used_exact (h : distinct e) (b : V → Bool) :
    Fintype.card (pin b e).Used = ∑ x, k x := by
  have hi : Function.Injective (image b e) := fun _ _ he => h.2 (congrArg Subtype.val he)
  let g := Equiv.ofBijective (image b e) ⟨hi,image_surjective _ _⟩
  rw [← Fintype.card_congr g,Fintype.card_sigma]
  simp only [Fintype.card_fin]

variable [DecidableEq V]

theorem count_distinct (h : distinct e) (b : V → Bool) :
    positions R n k b P e * 2 ^ (∑ x, k x) = dimension P := by
  obtain ⟨f⟩ := ordered_solution _ _ (distinct_ordered e h b)
  rw [← used_exact e h b]
  exact exact_count b e f

theorem count_same {b : V → Bool} {d : Bool} (hb : ∀ i : LabelIndex k, b i.1 = d) :
    positions R n k b P e * 2 ^ (∑ x, k x) = if distinct e then dimension P else 0 := by
  by_cases h : distinct e
  · rw [ite_eq_left h]
    exact count_distinct e h b
  have hs : Fintype.card (pin b e).Solution = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun f => h (distinct_of_solution e hb f)⟩
  rw [ite_eq_right h,pinned_count,hs,Nat.cast_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
