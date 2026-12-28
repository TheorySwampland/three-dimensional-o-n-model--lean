module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

/-! The actual overlap pattern of an unoriented matching. Both
orders of each selected segment are recorded. Consequently the
weight of an ordered pair of segments carries a factor one fourth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Trace (Strand openPiece root rank)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  (P : Stitch (At R n))

def segment (x : V) (q : Position (P x) 2) (d : Bool) : Half n :=
  (q.val (finTwoEquiv.symm d,false)).val

def strand (x : V) (q : Position (P x) 2) (d : Bool) :=
  (diagram P).piece (segment P x q d)

abbrev SlotAt (x : V) :=
  {q : Position (P x) 2 // Function.Injective (strand P x q) ∧
    ∀ d, openPiece (diagram P) (strand P x q d)}

abbrev Slot := Σ x : V, SlotAt P x

def asStrand (x : V) (q : SlotAt P x) (d : Bool) : Strand (diagram P) :=
  ⟨strand P x q.val d,q.property.2 d⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

def asMark (q : Slot P) : Overlap.Mark (diagram P).Piece where
  strand := ⟨strand P q.1 q.2.val,q.2.property.1⟩
  rank d := rank (root (asStrand P q.1 q.2 d)) (segment P q.1 q.2.val d)

def degree (x : V) := Fintype.card (At R n x) / 2

def cost (x : V) : ℝ := 1 / (4 * ((degree (R := R) (n := n) x:ℝ)+1) *
  ((degree (R := R) (n := n) x:ℝ)+2))

theorem cost_pos (x : V) : 0 < cost (R := R) (n := n) x := by unfold cost; positivity

theorem slot_count (x : V) :
    Fintype.card (SlotAt P x) ≤ Fintype.card (At R n x) ^ 2 := by
  let f (q : SlotAt P x) (i : Fin 2) := q.val.val (i,false)
  have hf : Function.Injective f := by
    intro q u h
    refine Subtype.ext (Subtype.ext (Function.Embedding.ext fun p => ?_))
    obtain ⟨i,d⟩ := p
    have ht : q.val.val (i,false) = u.val.val (i,false) := congrFun h i
    cases d
    · exact ht
    exact (q.val.property (i,false)).symm.trans
      ((congrArg (P x).val ht).trans (u.val.property (i,false)))
  exact (Fintype.card_le_of_injective f hf).trans_eq
    (by rw [Fintype.card_fun,Fintype.card_fin])

theorem slot_cost (x : V) :
    (Fintype.card (SlotAt P x) : ℝ) * cost (R := R) (n := n) x ≤ 1 := by
  let d := degree (R := R) (n := n) x
  have hd : Fintype.card (At R n x) ≤ 2 * (d+1) := by unfold d degree; omega
  have ht : ((Fintype.card (SlotAt P x) : ℝ)) ≤ (2*((d:ℝ)+1))^2 := by
    exact_mod_cast (slot_count P x).trans (Nat.pow_le_pow_left hd 2)
  rw [cost,← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact ht.trans (by unfold d; nlinarith [Nat.cast_nonneg (α := ℝ) (degree (R := R) (n := n) x)])

def atSite (x : V) (q : Slot P) := if q.1 = x then cost (R := R) (n := n) x else 0

theorem atSite_sum (x : V) :
    ∑ q, atSite P x q = Fintype.card (SlotAt P x) * cost (R := R) (n := n) x := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [atSite]
  intro y _ hy
  simp [atSite,hy]

def pattern : Overlap.Pattern V where
  Strand := (diagram P).Piece
  Slot := Slot P
  mark := asMark P
  weight := atSite P
  nonneg x _ := ite_nonneg (cost_pos (R := R) (n := n) x).le le_rfl
  bounded x := (atSite_sum P x).trans_le (slot_cost P x)

def overlap (R : Rotor V E) : Overlap.Law V where
  Outcome := Draw R
  μ := law R
  sample ω := pattern ω.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end

/-! Place one ordered pair at each distinct sampled site. The choices
inject into the complete list of local positions for the prescribed
second-harmonic insertions. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {m : ℕ} (t : Fin m → V)

def width (x : V) : ℕ := if x ∈ Set.range t then 2 else 0

theorem two (i : Fin m) : width t (t i) = 2 := ite_eq_left (Set.mem_range_self _)

def parity (i : Fin m) : Bool := decide (i.val % 2 = 0)

def signs : V → Bool := Function.extend t parity (fun _ => false)

theorem signs_at (ht : Function.Injective t) (i : Fin m) : signs t (t i) = parity i :=
  ht.extend_apply _ _ _

def emptyPosition {H : Type} (p : Pairing H) : Position p 0 :=
  ⟨⟨fun j => Fin.elim0 j.1,fun j => Fin.elim0 j.1⟩,fun j => Fin.elim0 j.1⟩

def resize {H : Type} {p : Pairing H} {r k : ℕ} (h : r = k)
    (q : Position p k) : Position p r := h.symm ▸ q

theorem resize_inj {H : Type} {p : Pairing H} {r k : ℕ} (h : r = k) :
    Function.Injective (resize (p := p) h) := by
  subst r
  exact Function.injective_id

abbrev ListAt (P : Stitch (At R n)) (t : Fin m → V) := ∀ i, SlotAt P (t i)

variable (f : ListAt P t)

def chooseAt (x : V) (hx : x ∈ Set.range t) : Position (P x) 2 :=
  hx.choose_spec ▸ (f hx.choose).val

theorem choose_at (ht : Function.Injective t) (i : Fin m) (hx : t i ∈ Set.range t) :
    chooseAt t f (t i) hx = (f i).val := by
  have hu (j : Fin m) (he : t j = t i) :
      (he ▸ (f j).val : Position (P (t i)) 2) = (f i).val := by
    obtain rfl := ht he
    rfl
  exact hu hx.choose hx.choose_spec

def encode : Marks (At R n) P (width t) :=
  fun x => if hx : x ∈ Set.range t then
    resize (ite_eq_left hx : width t x = 2) (chooseAt t f x hx)
  else resize (ite_eq_right hx : width t x = 0) (emptyPosition _)

theorem encode_at (ht : Function.Injective t) (i : Fin m) :
    encode t f (t i) = resize (two t i) (f i).val := by
  rw [encode,dite_eq_left (Set.mem_range_self i),choose_at t f ht]

theorem encode_inj (ht : Function.Injective t) : Function.Injective (encode (P := P) t) := by
  intro f g he
  funext i
  have hi := congrFun he (t i)
  rw [encode_at _ _ ht,encode_at _ _ ht] at hi
  exact Subtype.ext (resize_inj _ hi)

def which (i : Fin m) (d : Bool) : LabelIndex (width t) :=
  ⟨t i,Fin.cast (two t i).symm (finTwoEquiv.symm d)⟩

theorem which_all (u : LabelIndex (width t)) : ∃ i d, which t i d = u := by
  obtain ⟨x,l⟩ := u
  have hx : x ∈ Set.range t := by
    by_contra he
    have hl : l.val < width t x := l.isLt
    have hz : width t x = 0 := ite_eq_right he
    omega
  obtain ⟨i,rfl⟩ := hx
  exact ⟨i,finTwoEquiv (Fin.cast (two t i) l),by simp [which]⟩

private theorem resize_half {H : Type} {p : Pairing H} {r : ℕ} (h : r = 2)
    (q : Position p 2) (i : Fin 2) :
    (resize h q).val (Fin.cast h.symm i,false) = q.val (i,false) := by
  subst r; rfl

theorem which_half (ht : Function.Injective t) (i : Fin m) (d : Bool) :
    half (encode t f) (which t i d) false = segment P (t i) (f i).val d := by
  unfold which half segment
  simp only [encode_at _ _ ht,resize_half]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
