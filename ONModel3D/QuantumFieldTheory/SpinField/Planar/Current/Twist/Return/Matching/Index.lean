module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Half
public import Mathlib.Data.Fintype.CardEmbedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica.Label

/-! At each bond, inject the path positions into the available edge
copies and relabel the unused copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

variable {I D : Type} {f : I → D} {m : D → ℕ}

abbrev Slot (f : I → D) (e : D) := {t : I // f t = e}
abbrev Assignment (f : I → D) (m : D → ℕ) := ∀ e, Slot f e ↪ Fin (m e)

def occupied (u : Assignment f m) (x : Copy m) := x.2 ∈ Set.range (u x.1)

def index (u : Assignment f m) (j : I) : Copy m := ⟨f j,u (f j) ⟨j,rfl⟩⟩

theorem index_eq (u : Assignment f m) (j : I) {e : D} (hj : f j = e) :
    index u j = ⟨e,u e ⟨j,hj⟩⟩ := by subst e; rfl

theorem index_injective (u : Assignment f m) : Function.Injective (index u) := by
  intro i j h
  have he : f i = f j := congrArg Sigma.fst h
  rw [index_eq u i he] at h
  exact congrArg Subtype.val ((u (f j)).injective (eq_of_heq (Sigma.mk.inj h).2))

theorem occupied_iff (u : Assignment f m) (x : Copy m) :
    occupied u x ↔ ∃ j, index u j = x := by
  rcases x with ⟨e,j⟩
  constructor
  · rintro ⟨⟨t,ht⟩,hj⟩
    exact ⟨t,(index_eq u t ht).trans (congrArg (Sigma.mk e) hj)⟩
  · rintro ⟨t,he⟩
    have hf : f t = e := congrArg Sigma.fst he
    rw [index_eq u t hf] at he
    exact ⟨⟨t,hf⟩,eq_of_heq (Sigma.mk.inj he).2⟩

variable [Fintype I]

def rest (f : I → D) (m : D → ℕ) (e : D) := m e - Fintype.card (Slot f e)

theorem enough (u : Assignment f m) (e : D) : Fintype.card (Slot f e) ≤ m e :=
  (Fintype.card_le_of_embedding (u e)).trans_eq (Fintype.card_fin _)

abbrev Free (u : Assignment f m) (e : D) := {j : Fin (m e) // j ∉ Set.range (u e)}

theorem free_card (u : Assignment f m) (e : D) :
    Fintype.card (Free u e) = rest f m e := by
  have hj := Fintype.card_congr (Equiv.ofInjective (u e) (u e).injective)
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  unfold rest
  exact congrArg (m e - ·) hj.symm

def freeIndex (u : Assignment f m) (e : D) : Fin (rest f m e) ≃ Free u e :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (free_card u e).symm)

def keep (u : Assignment f m) (a : Copy (rest f m)) : Copy m :=
  ⟨a.1,(freeIndex u a.1 a.2).val⟩

theorem keep_injective (u : Assignment f m) : Function.Injective (keep u) := by
  rintro ⟨e,j⟩ ⟨e',k⟩ h
  have he : e = e' := congrArg Sigma.fst h
  subst e'
  exact congrArg (Sigma.mk e) ((freeIndex u e).injective
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)))

theorem keep_free (u : Assignment f m) (a : Copy (rest f m)) : ¬occupied u (keep u a) :=
  (freeIndex u a.1 a.2).property

theorem free_iff (u : Assignment f m) (x : Copy m) :
    ¬occupied u x ↔ ∃ y, keep u y = x := by
  rcases x with ⟨e,j⟩
  refine ⟨fun h => ?_,?_⟩
  · refine ⟨⟨e,(freeIndex u e).symm ⟨j,h⟩⟩,?_⟩
    exact congrArg (fun t : Free u e => (⟨e,t.val⟩ : Copy m))
      ((freeIndex u e).apply_symm_apply _)
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact keep_free _ _

def join (u : Assignment f m) : I ⊕ Copy (rest f m) ≃ Copy m := by
  refine Equiv.ofBijective (Sum.elim (index u) (keep u)) ⟨?_,?_⟩
  · rintro (i|j) (k|l) he
    · exact congrArg Sum.inl (index_injective u he)
    · exact False.elim (keep_free u l ((occupied_iff _ _).mpr ⟨i,he⟩))
    · exact False.elim (keep_free u j ((occupied_iff _ _).mpr ⟨k,he.symm⟩))
    · exact congrArg Sum.inr (keep_injective u he)
  · intro x
    by_cases hx : occupied u x
    · obtain ⟨i,hi⟩ := (occupied_iff _ _).mp hx
      exact ⟨.inl i,hi⟩
    obtain ⟨j,hj⟩ := (free_iff _ _).mp hx
    exact ⟨.inr j,hj⟩

theorem bit_unique (u : Assignment f m) {a b : Bits m}
    (hu : ∀ j, a (index u j) = b (index u j)) (hv : a ∘ keep u = b ∘ keep u) : a = b := by
  funext x
  obtain ⟨i|j,rfl⟩ := (join u).surjective x
  · exact hu i
  · exact congrFun hv j

variable [Fintype D]

theorem assignment_card (h : ∀ e, Fintype.card (Slot f e) ≤ m e) :
    (Fintype.card (Assignment f m) : ℝ) =
      (∏ e, ((m e).factorial : ℝ)) / (∏ e, ((rest f m e).factorial : ℝ)) := by
  rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.card_embedding_eq,Fintype.card_fin,rest,eq_div_iff (by positivity),mul_comm,
    ← Nat.cast_mul,Nat.factorial_mul_descFactorial (h e)]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {g : I → E ⊕ V} {n : E ⊕ V → ℕ} (R : Rotor V E)

def marked (u : Assignment g n) (x : V) (t : At R n x) : Prop :=
  occupied u t.val.1

theorem remaining_card (u : Assignment g n) (x : V) :
    Fintype.card {t : At R n x // ¬marked R u x t} = Fintype.card (At R (rest g n) x) := by
  let v : At R (rest g n) x → {t : At R n x // ¬marked R u x t} :=
    fun h => ⟨⟨(keep u h.val.1,h.val.2),h.property⟩,keep_free u h.val.1⟩
  refine (Fintype.card_congr (Equiv.ofBijective v ⟨?_,?_⟩)).symm
  · intro a b hab
    have he : (keep u a.val.1,a.val.2) = (keep u b.val.1,b.val.2) :=
      congrArg (fun t => t.val.val) hab
    have h2 := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext (keep_injective u (congrArg Prod.fst he)) h2)
  · rintro ⟨⟨⟨b,d⟩,hb⟩,hc⟩
    obtain ⟨a,ha⟩ := (free_iff u b).mp hc
    subst b
    exact ⟨⟨(a,d),hb⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end

/-! Read a closed path in the two angular orientations. The first
orientation has no net flux. The second contributes twice the charge
transferred to the residual graph. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

open Current.Field.Pair.Tape (edge flux)
open Replica (Word Step Ends transfer offset removed)
open NonGaussian.Bridge.Orientation (leg)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
  {I : Type} [Fintype I] {m : E ⊕ V → ℕ} {g : I → E ⊕ V}

def shift (g : I → E ⊕ V) (b : I → Bool) (x : V) : ℤ :=
  ∑ j, edge R x (g j) * sign (b j)

theorem flux_copies (a : Bits m) (x : V) :
    flux R a x = ∑ j : Copy m, edge R x j.1 * sign (a j) := by
  rw [Fintype.sum_sigma]
  simp only [flux,Finset.mul_sum]

theorem flux_split (u : Assignment g m) (a : Bits m) (x : V) :
    flux R a x = shift R g (a ∘ index u) x + flux R (a ∘ keep u) x := by
  rw [flux_copies,← (join u).sum_comp,Fintype.sum_sum_type,flux_copies]
  rfl

theorem accept_keep (u : Assignment g m) (a : Bits m) (A : V → ℤ) (b : I → Bool)
    (h : accepts R A a) (hb : ∀ j, a (index u j) = b j) :
    accepts R (A + shift R g b) (a ∘ keep u) := by
  intro x
  have he := h x
  rw [flux_split R u,show a ∘ index u = b from funext hb,← add_assoc] at he
  exact he

abbrev Path (E : Type) (k : ℕ) := Fin k → Step E
variable {k : ℕ}

def bond (p : Path E k) (j : Fin k) : E ⊕ V := .inl (p j).1.1
def primary (s : Step E) := s.1.2
def secondary (s : Step E) := if s.2 then s.1.2 else !s.1.2

omit [Fintype E] [Fintype V] in
theorem primary_step (s : Step E) (x : V) :
    edge R x (.inl s.1.1) * sign (primary s) =
      unit (R.base.head s.1) x - unit (R.base.tail s.1) x := by
  rcases s with ⟨⟨e,_|_⟩,b⟩ <;>
    simp [primary,unit,edge,leg,Pi.single_apply,NonGaussian.Bridge.Graph.tail,
      NonGaussian.Bridge.Graph.head,Rotor.base,sign,eq_comm]

omit [Fintype E] [Fintype V] in
theorem secondary_step (s : Step E) (x : V) :
    edge R x (.inl s.1.1) * sign (secondary s) =
      edge R x (.inl s.1.1) * sign (primary s) + 2 * transfer R s.1 s.2 0 x := by
  rw [primary_step]
  rcases s with ⟨a,_|_⟩
  · change edge R x (.inl a.1) * sign (!a.2) = _
    rw [sign_not,mul_neg]
    have h := primary_step R (a,false) x
    change edge R x (.inl a.1) * sign a.2 = _ at h
    simp only [transfer,Bool.false_eq_true,ite_false,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,h]
    ring
  · simpa [transfer,secondary,primary] using primary_step R (a,true) x

omit [Fintype E] [Fintype V] in
theorem shift_cons (p : Path E (k+1)) (b : Step E → Bool) (x : V) :
    shift R (bond p) (b ∘ p) x =
      edge R x (.inl (p 0).1.1) * sign (b (p 0)) +
        shift R (bond (fun j => p j.succ)) (b ∘ fun j => p j.succ) x := by
  rw [shift,Fin.sum_univ_succ]
  rfl

omit [Fintype E] [Fintype V] in
theorem path_flux (i y : V) (p : Path E k) (hp : Ends R i (List.ofFn p) y) (x : V) :
    shift R (bond p) (primary ∘ p) x = unit i x - unit y x ∧
      shift R (bond p) (secondary ∘ p) x =
        unit i x - unit y x + 2 * offset R (List.ofFn p) x := by
  induction k generalizing y with
  | zero =>
    simp only [List.ofFn_zero,Ends] at hp
    subst y
    simp [shift,offset]
  | succ k ih =>
    rw [List.ofFn_succ,Ends] at hp
    obtain ⟨hy,hh⟩ := hp
    obtain ⟨ha,hd⟩ := ih _ (fun j => p j.succ) hh
    rw [shift_cons,shift_cons R p secondary,secondary_step,primary_step,ha,hd,hy,
      List.ofFn_succ,offset,Pi.add_apply]
    constructor <;> ring

omit [Fintype E] [Fintype V] in
theorem removed_count (p : Path E k) (e : E ⊕ V) :
    Fintype.card (Slot (bond p) e) = removed (List.ofFn p) e := by
  have h (k : ℕ) (p : Path E k) :
      (∑ j, if bond p j = e then 1 else 0 : ℕ) = removed (List.ofFn p) e := by
    induction k with
    | zero => simp [removed]
    | succ k ih =>
      rw [Fin.sum_univ_succ,List.ofFn_succ,removed,Pi.add_apply,← ih]
      simp only [bond,Pi.single_apply,eq_comm]
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact h k p

omit [Fintype E] [Fintype V] in
theorem close_flux (i : V) (p : Path E k) (hp : Ends R i (List.ofFn p) i) :
    shift R (bond p) (primary ∘ p) = 0 ∧
      shift R (bond p) (secondary ∘ p) = offset R (List.ofFn p) + offset R (List.ofFn p) := by
  constructor <;> funext x
  · exact (path_flux R i i p hp x).1.trans (sub_self _)
  · rw [Pi.add_apply,(path_flux R i i p hp x).2,sub_self,zero_add,two_mul]

omit [Fintype E] [Fintype V] in
theorem recover_counts (p : Path E k) (u : Assignment (bond p) m) :
    rest (bond p) m + removed (List.ofFn p) = m := by
  funext e
  rw [Pi.add_apply,rest]
  refine Eq.trans ?_ (Nat.sub_add_cancel (enough u e))
  exact congrArg (_ + ·) ((removed_count p e).symm.trans
    (congrArg (@Fintype.card _) (Subsingleton.elim ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end
