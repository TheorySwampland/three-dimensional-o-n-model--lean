module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching.Orbit

/-! Count the events with a prescribed closed word and a fixed
injection into the edge labels. The leftover orientations satisfy
their own conservation laws, and the unexposed matchings have the
factorials of the leftover degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

open Current.Field.Pair.Tape (diagram stitch_at local_flux)
open Replica (offset visits)
set_option synthInstance.maxSize 1024

theorem fiber_count {T U : Type} [Fintype T] [Fintype U] [DecidableEq U] (f : T → U)
    {B : ℝ} (h : ∀ u, (Fintype.card {t // f t = u} : ℝ) ≤ B) :
    (Fintype.card T : ℝ) ≤ Fintype.card U * B := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma,Nat.cast_sum,
    ← nsmul_eq_mul,← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun u _ => h u

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {R : Rotor V E} {m : E ⊕ V → ℕ} {K : V → ℕ} {P : Stitch (At R m)}
  {e : Marks (At R m) P K} {a : Bits m} {D S : V → ℤ} {i : V} {k : ℕ}

def positive (K : V → ℕ) (x : V) := Current.Field.Pair.source (K x) true

theorem valid_accepts (h : legal (At R m) K (pointing R a) (fun _ => true) P e) :
    accepts R (positive K) a := by
  intro x
  have hl := Choose.matching ((Current.Field.Pair.split _ _ _).symm
    ⟨P x,e x,h x⟩)
  have hb := balanced_of_compatible hl.property
  have he := (extended_iff (K x) (pointing R a x) true).mp hb
  rw [local_flux] at he
  exact he

theorem copies_card (R : Rotor V E) (m : E ⊕ V → ℕ) (D : V → ℤ) :
    (Fintype.card {a : Bits m // accepts R D a} : ℝ) = copies R m D := by
  rw [copies,Fintype.card_subtype,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem visits_pos (R : Rotor V E) (m : E ⊕ V → ℕ) (K : V → ℕ) (x : V) :
    visits R m (positive K) x = Fintype.card (At R m x) / 2 + K x := by
  have he : (positive K x).toNat = K x * 2 := by simp [positive,Current.Field.Pair.source,sign]; omega
  rw [visits,he]
  omega

theorem denominator_pos_eq (R : Rotor V E) (m : E ⊕ V → ℕ) (K : V → ℕ) :
    Replica.denominator (visits R m (positive K)) = denominator (At R m) K := by
  simp only [Replica.denominator,visits_pos,denominator,localFactor]

variable {T : Type} [Fintype T] {p : Path E k} {u : Assignment (bond p) m}

theorem matching_bound
    (P : T → Stitch (At R m)) (e : ∀ t, Marks (At R m) (P t) K)
    (a d : T → Bits m) (o : ∀ t, Option (Out (e t) (a t) i))
    (hl : ∀ t, legal (At R m) K (pointing R (a t)) (fun _ => true) (P t) (e t))
    (hc : ∀ t, Certified (e t) (a t) (d t) i (o t) p u)
    (ha : ∀ t v, a t = a v)
    (hi : Function.Injective fun t => (⟨P t,e t⟩ : Σ p : Stitch (At R m), Marks (At R m) p K)) :
    (Fintype.card T : ℝ) ≤ denominator (At R (rest (bond p) m)) K := by
  rcases isEmpty_or_nonempty T with h|⟨⟨t₀⟩⟩
  · rw [Fintype.card_eq_zero_iff.mpr h,Nat.cast_zero]
    exact (denominator_pos _ _).le
  have h1 (t : T) : legal (At R m) K (pointing R (a t₀)) (fun _ => true) (P t) (e t) := by
    rw [ha t₀ t]
    exact hl t
  have h2 (t : T) (x : V) (v : At R m x) (hv : marked R u x v) :
      v ∉ Set.range (e t x).val :=
    (hc t).free hv x v rfl
  have h3 (t : T) (x : V) (v : At R m x) (hv : marked R u x v) :
      marked R u x ((P t x).val v) := by
    have he := (hc t).preserved (w := v.val) hv
    rw [stitch_at] at he
    exact he
  have h4 (t l : T) (x : V) (v : At R m x) (hv : marked R u x v) :
      (P t x).val v = (P l x).val v := by
    have he := (hc t).agree (hc l) (w := v.val) hv
    rw [stitch_at,stitch_at] at he
    exact Subtype.ext he
  have hb := ports (marked R u) K (fun _ => true) P e h1 hi h2 h3 h4
  simp only [remaining_card] at hb
  simpa only [Nat.cast_prod,denominator,localFactor] using (Nat.cast_le (α := ℝ)).mpr hb

def retained (u : Assignment (bond p) m) (a d : Bits m) :=
  (a ∘ keep u,d ∘ keep u)

theorem projected (A : V → ℤ) (k : ℕ) (p : Path E k) (u : Assignment (bond p) m)
    (a d : Bits m) (o : Option (Out e a i))
    (hl : legal (At R m) K (pointing R a) (fun _ => true) P e)
    (hd : accepts R A d) (hc : Certified e a d i o p u) :
    accepts R (positive K) (retained u a d).1 ∧
    accepts R (A + (offset R (List.ofFn p) + offset R (List.ofFn p))) (retained u a d).2 := by
  obtain ⟨h1,h2⟩ := close_flux R i p hc.ends
  have hu := accept_keep R u a _ (primary ∘ p) (valid_accepts hl) hc.main
  have hv := accept_keep R u d _ (secondary ∘ p) hd hc.auxiliary
  rw [h1,add_zero] at hu
  rw [h2] at hv
  exact ⟨hu,hv⟩

theorem selected_count
    (P : T → Stitch (At R m)) (e : ∀ t, Marks (At R m) (P t) K)
    (a d : T → Bits m) (o : ∀ t, Option (Out (e t) (a t) i))
    (hl : ∀ t, legal (At R m) K (pointing R (a t)) (fun _ => true) (P t) (e t))
    (hd : ∀ t, accepts R S (d t)) (hc : ∀ t, Certified (e t) (a t) (d t) i (o t) p u)
    (hi : ∀ t v, a t = a v → d t = d v →
      (⟨P t,e t⟩ : Σ p : Stitch (At R m), Marks (At R m) p K) = ⟨P v,e v⟩ → t = v) :
    (Fintype.card T : ℝ) ≤ denominator (At R (rest (bond p) m)) K *
      (copies R (rest (bond p) m) (positive K) *
        copies R (rest (bond p) m) (S + (offset R (List.ofFn p) + offset R (List.ofFn p)))) := by
  let n := rest (bond p) m
  let B := S + (offset R (List.ofFn p) + offset R (List.ofFn p))
  let U := {a : Bits n // accepts R (positive K) a} × {d : Bits n // accepts R B d}
  have hq (t : T) := projected S k p u (a t) (d t) (o t) (hl t) (hd t) (hc t)
  let f (t : T) : U := (⟨a t ∘ keep u,(hq t).1⟩,⟨d t ∘ keep u,(hq t).2⟩)
  have he : (Fintype.card U : ℝ) = copies R n (positive K) * copies R n B := by
    rw [Fintype.card_prod,Nat.cast_mul,copies_card,copies_card]
  rw [mul_comm,← he]
  refine fiber_count f fun z => ?_
  have ha (t v : {t // f t = z}) : a t.val = a v.val :=
    bit_unique u (fun j => ((hc t.val).main j).trans ((hc v.val).main j).symm)
      (congrArg (fun r : U => r.1.val) (t.property.trans v.property.symm))
  have hd' (t v : {t // f t = z}) : d t.val = d v.val :=
    bit_unique u (fun j => ((hc t.val).auxiliary j).trans ((hc v.val).auxiliary j).symm)
      (congrArg (fun r : U => r.2.val) (t.property.trans v.property.symm))
  exact matching_bound (fun t => P t.val) (fun t => e t.val)
    (fun t => a t.val) (fun t => d t.val) (fun t => o t.val)
    (fun t => hl t.val) (fun t => hc t.val) ha
    (fun t v e => Subtype.ext (hi _ _ (ha t v) (hd' t v) e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end

/-! Count the marked outcomes and their fibers over the word of
the designated internal component. The empty slot is an outcome
with the empty word. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

open Current.Field.Pair.Tape (positions copies_nonneg)
open Replica (Ends offset)
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (R : Rotor V E) (m : E ⊕ V → ℕ) (K : V → ℕ) (S : V → ℤ) (i : V)

abbrev Sheet := Σ p : Stitch (At R m), Marks (At R m) p K

abbrev Options (z : Sheet R m K) :=
  {a : Bits m // legal (At R m) K (pointing R a) (fun _ => true) z.1 z.2}

abbrev Event := Σ z : Sheet R m K, Σ a : Options R m K z,
  {d : Bits m // accepts R S d} × Option (Out z.2 a.val i)

def reward := ∑ P : Stitch (At R m), ∑ e : Marks (At R m) P K,
  positions R m K (fun _ => true) P e * leftover e i

def choices : ℝ := ((Fintype.card (At R m i) / 2 + K i : ℕ) + 1 : ℝ)

theorem choices_pos : 0 < choices R m K i := by unfold choices; positivity

theorem options_card (z : Sheet R m K) :
    (Fintype.card (Options R m K z) : ℝ) = positions R m K (fun _ => true) z.1 z.2 := by
  rw [positions,Fintype.card_subtype,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem event_count : (Fintype.card (Event R m K S i) : ℝ) =
    reward R m K i * copies R m S * choices R m K i := by
  have he (z : Sheet R m K) (a : Options R m K z) :
      (Fintype.card (Option (Out z.2 a.val i)) : ℝ) = leftover z.2 i * choices R m K i := by
    rw [leftover_eq _ i a.property]
    exact (div_mul_cancel₀ _ (choices_pos R m K i).ne').symm
  rw [Fintype.card_sigma,Nat.cast_sum,Fintype.sum_sigma,reward,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fintype.card_sigma,Nat.cast_sum,Fintype.card_prod,Nat.cast_mul,copies_card]
  let z : Sheet R m K := ⟨p,e⟩
  refine Eq.trans (b := ∑ _a : Options R m K z, copies R m S * (leftover e i * choices R m K i))
    (Finset.sum_congr rfl fun a _ => congrArg (copies R m S * ·) (he z a)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,options_card]
  dsimp only [z]
  ring

abbrev Book := Σ k : Fin (Fintype.card (Copy m)+1),
  Σ p : Path E k.val, Assignment (bond p) m

def Describes (t : Event R m K S i) (b : Book m) :=
  Certified t.1.2 t.2.1.val t.2.2.1.val i t.2.2.2 b.2.1 b.2.2

theorem has_book (t : Event R m K S i) : ∃ b, Describes R m K S i t b := by
  obtain ⟨n,p,u,h⟩ := certify t.2.2.1.val t.2.2.2 t.2.1.property
  have hk : n ≤ Fintype.card (Copy m) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (index u) (index_injective u)
  exact ⟨⟨⟨n,Nat.lt_succ_of_le hk⟩,p,u⟩,h⟩

def encode (t : Event R m K S i) : Book m := (has_book R m K S i t).choose

abbrev Entry (b : Book m) := {t : Event R m K S i // encode R m K S i t = b}

theorem entry_reads (b : Book m) (t : Entry R m K S i b) :
    Describes R m K S i t.val b := by
  exact (congrArg (Describes R m K S i t.val) t.property).mp (has_book R m K S i t.val).choose_spec

theorem event_unique (b : Book m) (t v : Event R m K S i)
    (ht : Describes R m K S i t b) (hv : Describes R m K S i v b)
    (h1 : t.2.1.val = v.2.1.val) (h2 : t.2.2.1.val = v.2.2.1.val) (he : t.1 = v.1) :
    t = v := by
  rcases t with ⟨p,a,d,o⟩
  rcases v with ⟨p',a',d',o'⟩
  change p = p' at he
  subst p'
  have ha : a = a' := Subtype.ext h1
  have hd : d = d' := Subtype.ext h2
  subst a' d'
  have ho : o = o' := Certified.unique ht hv
  subst o'
  rfl

def restCount {k : ℕ} (p : Path E k) :=
  let n := rest (bond p) m
  denominator (At R n) K *
    (copies R n (positive K) * copies R n (S + (offset R (List.ofFn p) + offset R (List.ofFn p))))

theorem restCount_nonneg {k : ℕ} (p : Path E k) :
    0 ≤ restCount R m K S p := mul_nonneg (denominator_pos _ _).le
      (mul_nonneg (copies_nonneg _ _ _) (copies_nonneg _ _ _))

theorem entry_count (b : Book m) :
    (Fintype.card (Entry R m K S i b) : ℝ) ≤
      if Ends R i (List.ofFn b.2.1) i then restCount R m K S b.2.1 else 0 := by
  have hc (t : Entry R m K S i b) := entry_reads R m K S i b t
  unfold Describes at hc
  split
  · refine selected_count (p := b.2.1) (u := b.2.2)
      (fun t : Entry R m K S i b => t.val.1.1) (fun t => t.val.1.2)
      (fun t => t.val.2.1.val) (fun t => t.val.2.2.1.val) (fun t => t.val.2.2.2)
      (fun t => t.val.2.1.property) (fun t => t.val.2.2.1.property) hc ?_
    intro t v h1 h2 he
    exact Subtype.ext (event_unique R m K S i b _ _ (hc t) (hc v) h1 h2 he)
  · rename_i hn
    have hz : IsEmpty (Entry R m K S i b) := ⟨fun t => hn (hc t).ends⟩
    rw [Fintype.card_eq_zero_iff.mpr hz,Nat.cast_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end
