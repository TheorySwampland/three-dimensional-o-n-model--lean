module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica.Word

/-! Restoring the traversed edges changes the weight by a falling
factorial for the chosen labels. The holding denominators at all
other sites give the ratios of the local matching counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open Current.Field.Pair.Tape (Half At Bits place pointing local_flux accepts copies copies_nonneg)
open Current.Field.Trail (Weight Radius cut cut_apply full)
open XY.Current.Label (sign)
open Rotor (extend)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

open Finset
open PhaseDiagram.XY.Current (Arrow ratePower ratePower_single)
open NonGaussian.Bridge.Sector (ratePower_add)
open Current.Field.Pair.Tape (endpoint)

/-- Multiplicities of the edges disclosed by the word. -/
def removed : Word E → E ⊕ V → ℕ
  | [] => 0
  | a :: p => Pi.single (.inl a.1.1) 1 + removed p

theorem incidence (m : E ⊕ V → ℕ) (x : V) :
    Fintype.card (At R m x) = ∑ e, m e *
      (∑ b : Bool, if endpoint R e b = some x then 1 else 0) := by
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (∑ _j : Fin (m e), ∑ b : Bool, if endpoint R e b = some x then (1:ℕ) else 0) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem incidence_add (m n : E ⊕ V → ℕ) (x : V) :
    Fintype.card (At R (m+n) x) = Fintype.card (At R m x) + Fintype.card (At R n x) := by
  simp only [incidence,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem incidence_edge (a : Arrow E) (x : V) :
    Fintype.card (At R (Pi.single (.inl a.1) 1) x) =
      tag (R.base.tail a) x + tag (R.base.head a) x := by
  rw [incidence,Finset.sum_eq_single_of_mem (.inl a.1) (mem_univ _),Pi.single_eq_same,
    one_mul,Fintype.sum_bool]
  · rcases a with ⟨e,_|_⟩ <;>
      simp [endpoint,NonGaussian.Bridge.Graph.tail,NonGaussian.Bridge.Graph.head,
        Rotor.base,tag,Pi.single_apply,eq_comm,add_comm]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_mul]

theorem incidence_stops (i : V) (p : Word E) (x : V) (h : Ends R i p x) (z : V) :
    Fintype.card (At R (removed p) z) + tag x z + tag i z = 2 * stops R i p z := by
  induction p generalizing x with
  | nil =>
    rw [Ends] at h
    subst x
    rw [removed,stops,incidence]
    simp [two_mul]
  | cons a p ih =>
    rw [Ends] at h
    obtain ⟨ht,hp⟩ := h
    have he := ih _ hp
    rw [removed,incidence_add,incidence_edge,stops,Pi.add_apply,ht]
    omega

theorem restored_visits (i : V) (p : Word E) (h : Ends R i p i) (n : E ⊕ V → ℕ)
    (C : V → ℤ) :
    visits R n C + stops R i p = visits R (n + removed p) C + tag i := by
  funext x
  have ht := incidence_stops R i p i h x
  simp only [Pi.add_apply,visits,incidence_add]
  omega

def denominator {I : Type} [Fintype I] (m : I → ℕ) : ℝ := ∏ x, ((m x).factorial : ℝ)

theorem denominator_pos {I : Type} [Fintype I] (m : I → ℕ) :
    0 < denominator m := Finset.prod_pos fun _ _ => by positivity

theorem denominator_step (m : V → ℕ) (i : V) :
    denominator (m + tag i) = denominator m * (m i + 1 : ℝ) := by
  rw [denominator,denominator,← Finset.prod_erase_mul _ _ (mem_univ i),
    ← Finset.prod_erase_mul _ (fun x => ((m x).factorial : ℝ)) (mem_univ i),mul_assoc]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x hx => ?_) ?_
  · simp [tag,(mem_erase.mp hx).1]
  · simp [tag,Nat.factorial_succ,mul_comm]

omit [DecidableEq V] in
theorem factor_eq (d r : V → ℕ) : factor d r = denominator d / denominator (d+r) := by
  rw [factor,Finset.prod_div_distrib]
  rfl

omit [DecidableEq V] in
theorem rate_product (n : E ⊕ V → ℕ) :
    baseWeight R n * denominator n = ratePower (fun e => R.rate e / 2) n := by
  rw [baseWeight,XY.Current.weight,denominator,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => div_mul_cancel₀ _ (by positivity)

theorem rate_removed (p : Word E) :
    ratePower (fun e => R.rate e / 2) (removed p) = rates R p := by
  induction p with
  | nil => simp [ratePower,removed,rates]
  | cons a p ih =>
    rw [removed,ratePower_add,ratePower_single,ih,rates]
    rfl

theorem rate_restore (n : E ⊕ V → ℕ) (p : Word E) :
    rates R p * baseWeight R n =
      baseWeight R (n + removed p) * (denominator (n + removed p) / denominator n) := by
  rw [← mul_div_assoc,rate_product,ratePower_add,rate_removed,← rate_product,
    eq_div_iff (denominator_pos _).ne']
  ring

def labelled (i : V) (A B : V → ℤ) (p : Word E) (n : E ⊕ V → ℕ) :=
  let m := n + removed p
  let d := visits R m (A-B)
  if Ends R i p i then
    baseWeight R m * (denominator m / denominator n) *
    (denominator (visits R n (A-B)) / (denominator d * (d i + 1 : ℝ))) *
    (copies R n (A-B) * copies R n (A+B+(offset R p+offset R p)))
  else 0

theorem ticket_labelled (i : V) (A B : V → ℤ) (p : Word E) (n : E ⊕ V → ℕ) :
    ticket R i (amount R n A B) p i 0 (visits R n (A-B)) = labelled R i A B p n := by
  simp only [ticket,labelled,zero_add]
  split
  · rename_i hp
    rw [amount,factor_eq,restored_visits R i p hp,denominator_step,← rate_restore]
    ring
  · rfl

theorem contribution_labelled (i : V) (A B : V → ℤ) (k : ℕ) (n : E ⊕ V → ℕ) :
    contribution R i A B k n = ∑ p : Fin k → Step E, labelled R i A B (List.ofFn p) n := by
  rw [contribution_list]
  exact Finset.sum_congr rfl fun _ _ => ticket_labelled _ _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica
end
