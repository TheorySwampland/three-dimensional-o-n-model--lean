module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelPair

/-! The two signed fluxes are the sum and difference of the original
fluxes. Their copywise sign product reads the colour. Reversing the first
direction on a fixed set of labels is an involution preserving the numbered
bond weight, before imposing the charge constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

theorem measurable_tally : Measurable tally := measurable_of_countable _

theorem measurable_draw : Measurable draw := measurable_of_countable _

theorem draw_weight (β : ℝ) (u : BondTape) :
    weight (fun _ => β/2) (tally u) * (draw (tally u)).toMeasure.real {u} =
      (β/2) ^ u.1 / u.1.factorial := by
  rw [measureReal_def,draw_singleton,ite_eq_left rfl,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← div_eq_mul_inv,weight_div_card,tally,sum_counts]

variable {m : ℕ}

theorem sum_copies (t : Tape m) (g : Kind → ℤ) :
    ∑ j, g (kind t j) = ∑ i, (counts t i : ℤ) * g i := by
  calc
    _ = ∑ p : Σ i, Positions t i, g (kind t p.2.val) :=
      ((Equiv.sigmaFiberEquiv (kind t)).sum_comp (fun j => g (kind t j))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _ : Positions t i, g i :=
          Finset.sum_congr rfl fun j _ => congrArg g j.property
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,counts]

theorem sum_directions (t : Tape m) (f : Bool × Bool → ℤ) :
    ∑ j, f (t j) = ∑ i, (counts t i : ℤ) * f (directions i) := by
  simpa only [Function.comp_apply,kind,Equiv.apply_symm_apply] using sum_copies t (f ∘ directions)

private theorem sum_four (t : Tape m) (f : Bool × Bool → ℤ) :
    ∑ j, f (t j) =
      (counts t (.red,true) : ℤ) * f (true,true) + (counts t (.red,false) : ℤ) * f (false,false) +
      ((counts t (.blue,true) : ℤ) * f (true,false) + (counts t (.blue,false) : ℤ) * f (false,true)) := by
  rw [sum_directions,Fintype.sum_prod_type,
    show (Finset.univ : Finset Colour) = {.red,.blue} by decide,
    Finset.sum_pair (show Colour.red ≠ .blue by decide)]
  simp only [Fintype.sum_bool]
  rfl

def sign (a : Bool) : ℤ := if a then 1 else -1

@[simp] theorem sign_true : sign true = 1 := rfl

@[simp] theorem sign_false : sign false = -1 := rfl

theorem sign_not (a : Bool) : sign (!a) = -sign a := by cases a <;> decide

def reading (p : Bool × Bool) : ℤ := sign p.1 * sign p.2

@[simp] theorem reading_red (a : Bool) : reading (directions (.red,a)) = 1 := by
  cases a <;> decide

@[simp] theorem reading_blue (a : Bool) : reading (directions (.blue,a)) = -1 := by
  cases a <;> decide

theorem sum_A (t : Tape m) :
    ∑ j, sign (t j).1 =
      ((counts t (.red,true) : ℤ) - counts t (.red,false)) +
      ((counts t (.blue,true) : ℤ) - counts t (.blue,false)) := by
  rw [sum_four t (fun p => sign p.1)]
  simp only [sign_true,sign_false]
  ring

theorem sum_D (t : Tape m) :
    ∑ j, sign (t j).2 =
      ((counts t (.red,true) : ℤ) - counts t (.red,false)) -
      ((counts t (.blue,true) : ℤ) - counts t (.blue,false)) := by
  rw [sum_four t (fun p => sign p.2)]
  simp only [sign_true,sign_false]
  ring

theorem sum_reading (t : Tape m) :
    ∑ j, reading (t j) =
      ((counts t (.red,true) + counts t (.red,false) : ℕ) : ℤ) -
      ((counts t (.blue,true) + counts t (.blue,false) : ℕ) : ℤ) := by
  rw [sum_four t reading]
  simp only [reading,sign_true,sign_false,Nat.cast_add]
  ring

theorem sum_reading_joint {E : Type} (r b : Arrow E → ℕ) (e : E) (t : Fibre (joint r b e)) :
    ∑ j, reading (t.val j) = (count r e : ℤ) - count b e := by
  rw [sum_reading,t.property]
  rfl

def turn (p : Bool × Bool) : Bool × Bool := (!p.1,p.2)

theorem turn_red (a : Bool) : turn (directions (.red,a)) = directions (.blue,!a) := by
  cases a <;> rfl

theorem turn_blue (a : Bool) : turn (directions (.blue,a)) = directions (.red,!a) := rfl

@[simp] theorem turn_turn (p : Bool × Bool) : turn (turn p) = p := by
  simp [turn]

theorem reading_turn (p : Bool × Bool) : reading (turn p) = -reading p := by
  simp only [reading,turn,sign_not,neg_mul]

def flipFirst (s : Finset (Fin m)) (t : Tape m) : Tape m :=
  fun j => if j ∈ s then turn (t j) else t j

theorem flipFirst_second (s : Finset (Fin m)) (t : Tape m) (j : Fin m) :
    (flipFirst s t j).2 = (t j).2 := by
  unfold flipFirst
  split <;> rfl

theorem flipFirst_involutive (s : Finset (Fin m)) : Function.Involutive (flipFirst s) := by
  intro t
  funext j
  by_cases h : j ∈ s <;> simp [flipFirst,h]

def flipFirstPerm (s : Finset (Fin m)) : Equiv.Perm (Tape m) :=
  (flipFirst_involutive s).toPerm _

theorem sum_flipFirst (s : Finset (Fin m)) (t : Tape m) (f : Bool × Bool → ℤ)
    (hf : ∀ p, f (turn p) = -f p) :
    ∑ j, f (flipFirst s t j) = (∑ j, f (t j)) - 2 * ∑ j ∈ s, f (t j) := by
  have he (j : Fin m) :
      f (flipFirst s t j) = f (t j) - 2 * (if j ∈ s then f (t j) else 0) := by
    by_cases h : j ∈ s
    · rw [flipFirst,ite_eq_left h,hf,ite_eq_left h]
      ring
    · rw [flipFirst,ite_eq_right h,ite_eq_right h,mul_zero,sub_zero]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem sum_A_flipFirst (s : Finset (Fin m)) (t : Tape m) :
    ∑ j, sign (flipFirst s t j).1 = (∑ j, sign (t j).1) - 2 * ∑ j ∈ s, sign (t j).1 :=
  sum_flipFirst s t (fun p => sign p.1) fun p => sign_not p.1

theorem sum_reading_flipFirst (s : Finset (Fin m)) (t : Tape m) :
    ∑ j, reading (flipFirst s t j) = (∑ j, reading (t j)) - 2 * ∑ j ∈ s, reading (t j) :=
  sum_flipFirst s t reading reading_turn

theorem flipFirst_weight (β : ℝ) (s : Finset (Fin m)) (t : Tape m) :
    weight (fun _ => β/2) (counts (flipFirst s t)) *
        (draw (counts (flipFirst s t))).toMeasure.real {⟨m,flipFirst s t⟩} =
      weight (fun _ => β/2) (counts t) * (draw (counts t)).toMeasure.real {⟨m,t⟩} :=
  (draw_weight β ⟨m,flipFirst s t⟩).trans (draw_weight β ⟨m,t⟩).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
