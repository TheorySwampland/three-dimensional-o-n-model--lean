module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Box
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Perm

/-! Numbering the copies of one bond uniformly replaces the four factorial
denominators of the two currents by the factorial of the total multiplicity.
Only the first direction is reversed when switching the colour of a copy
and reversing its original arrow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

abbrev Kind := Colour × Bool

/-- The original arrow direction is `A`. The second direction `D` agrees
with it on red copies and is opposite to it on blue copies. -/
def directions : Kind ≃ Bool × Bool where
  toFun p := (p.2,match p.1 with
    | .red => p.2
    | .blue => !p.2)
  invFun p := (if p.1 = p.2 then .red else .blue,p.1)
  left_inv := by
    rintro ⟨c,d⟩
    cases c <;> cases d <;> rfl
  right_inv := by
    rintro ⟨a,d⟩
    cases a <;> cases d <;> rfl

@[simp] theorem directions_red (a : Bool) : directions (.red,a) = (a,a) := rfl

@[simp] theorem directions_blue (a : Bool) : directions (.blue,a) = (a,!a) := rfl

theorem directions_symm (a d : Bool) :
    directions.symm (a,d) = (if a = d then .red else .blue,a) := rfl

/-- The pair of directions at each numbered copy of a single bond. -/
abbrev Tape (m : ℕ) := Fin m → Bool × Bool

variable {m : ℕ}

def kind (t : Tape m) (j : Fin m) : Kind := directions.symm (t j)

abbrev Positions (t : Tape m) (i : Kind) := {j : Fin m // kind t j = i}

def counts (t : Tape m) (i : Kind) : ℕ := Fintype.card (Positions t i)

theorem sum_counts (t : Tape m) : ∑ i, counts t i = m := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (kind t))
  rw [Fintype.card_sigma,Fintype.card_fin] at h
  exact h

/-- Distinct assignments of the four kinds to the numbered copies. -/
abbrev Fibre (k : Kind → ℕ) := {t : Tape (∑ i, k i) // counts t = k}

/- Temporarily distinguish copies even within a single kind. An assignment
with its within-kind bijections is precisely a bijection onto all labels. -/
private abbrev Slot (k : Kind → ℕ) := Σ i, Fin (k i)

private abbrev Numbering (k : Kind → ℕ) :=
  Σ t : Fibre k, ∀ i, Fin (k i) ≃ Positions t.val i

private def assemble (k : Kind → ℕ) (x : Numbering k) : Slot k ≃ Fin (∑ i, k i) :=
  (Equiv.sigmaCongrRight x.2).trans (Equiv.sigmaFiberEquiv (kind x.1.val))

private theorem assemble_injective (k : Kind → ℕ) : Function.Injective (assemble k) := by
  rintro ⟨t,f⟩ ⟨u,g⟩ h
  have htu : t = u := by
    apply Subtype.ext
    funext j
    obtain ⟨⟨i,a⟩,rfl⟩ := (assemble k ⟨t,f⟩).surjective j
    apply directions.symm.injective
    change kind t.val (assemble k ⟨t,f⟩ ⟨i,a⟩) = kind u.val (assemble k ⟨t,f⟩ ⟨i,a⟩)
    refine (f i a).property.trans ?_
    rw [h]
    exact (g i a).property.symm
  subst u
  have hfg : f = g := by
    funext i
    apply Equiv.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun e : Slot k ≃ Fin (∑ j, k j) => e ⟨i,a⟩) h
  rw [hfg]

private theorem assemble_surjective (k : Kind → ℕ) : Function.Surjective (assemble k) := by
  intro e
  let t : Tape (∑ i, k i) := fun j => directions (e.symm j).1
  let f (i : Kind) (a : Fin (k i)) : Positions t i := ⟨e ⟨i,a⟩,by simp [kind,t]⟩
  have hf (i : Kind) : Function.Bijective (f i) := by
    constructor
    · intro a b h
      exact sigma_mk_injective (β := fun j : Kind => Fin (k j)) (i := i)
        (e.injective (congrArg Subtype.val h))
    · rintro ⟨j,hj⟩
      obtain ⟨⟨l,a⟩,rfl⟩ := e.surjective j
      have hl : l = i := by simpa [kind,t] using hj
      subst l
      exact ⟨a,rfl⟩
  let g (i : Kind) := Equiv.ofBijective (f i) (hf i)
  have ht : counts t = k := by
    funext i
    exact (Fintype.card_congr (g i)).symm.trans (Fintype.card_fin _)
  refine ⟨⟨⟨t,ht⟩,g⟩,?_⟩
  apply Equiv.ext
  rintro ⟨i,a⟩
  rfl

theorem prod_factorial_mul_card (k : Kind → ℕ) :
    (∏ i, (k i).factorial) * Fintype.card (Fibre k) = (∑ i, k i).factorial := by
  have hi (t : Fibre k) (i : Kind) :
      Fintype.card (Fin (k i) ≃ Positions t.val i) = (k i).factorial := by
    have h : Fintype.card (Fin (k i)) = Fintype.card (Positions t.val i) :=
      (Fintype.card_fin _).trans (congrFun t.property i).symm
    rw [Fintype.card_equiv (Fintype.equivOfCardEq h),Fintype.card_fin]
  have hs : Fintype.card (Slot k) = Fintype.card (Fin (∑ i, k i)) := by simp [Slot]
  calc
    _ = Fintype.card (Numbering k) := by
      change _ = Fintype.card (Σ t : Fibre k, ∀ i, Fin (k i) ≃ Positions t.val i)
      rw [Fintype.card_sigma]
      simp only [Fintype.card_pi,hi,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]
    _ = Fintype.card (Slot k ≃ Fin (∑ i, k i)) :=
      Fintype.card_congr (Equiv.ofBijective (assemble k)
        ⟨assemble_injective k,assemble_surjective k⟩)
    _ = _ := by rw [Fintype.card_equiv (Fintype.equivOfCardEq hs),hs,Fintype.card_fin]

theorem card_fibre (k : Kind → ℕ) :
    Fintype.card (Fibre k) = Nat.multinomial Finset.univ k :=
  Nat.mul_left_cancel (Nat.prod_factorial_pos Finset.univ k)
    ((prod_factorial_mul_card k).trans (Nat.multinomial_spec _ _).symm)

theorem card_fibre_pos (k : Kind → ℕ) : 0 < Fintype.card (Fibre k) := by
  rw [card_fibre]
  exact Nat.multinomial_pos _ _

theorem weight_div_card (β : ℝ) (k : Kind → ℕ) :
    weight (fun _ => β/2) k / Fintype.card (Fibre k) =
      (β/2) ^ (∑ i, k i) / (∑ i, k i).factorial := by
  rw [weight,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,div_div,
    ← Nat.cast_prod,← Nat.cast_mul,prod_factorial_mul_card]

theorem weight_prod {E : Type} [Fintype E] [DecidableEq E] (β : E → ℝ) (k : E → Kind → ℕ) :
    (∏ e, weight (fun _ => β e / 2) (k e)) / Fintype.card (∀ e, Fibre (k e)) =
      weight (fun e => β e / 2) (fun e => ∑ i, k e i) := by
  rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun e _ => weight_div_card (β e) (k e)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
