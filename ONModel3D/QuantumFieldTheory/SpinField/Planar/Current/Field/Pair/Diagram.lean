module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Count

/-! From local matchings to a finite diagram of loops and open
strands. Orientations of this diagram are exactly the allowed
direction bits of the unmarked diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} (P : Stitch (At R n))

def stitch (h : Half n) : Half n :=
  if he : ∃ x, place R h = some x then
    ((P he.choose).val ⟨h,he.choose_spec⟩).val
  else h

theorem stitch_none {h : Half n} (hh : place R h = none) : stitch P h = h := by
  simp [stitch,hh]

theorem stitch_at {x : V} (t : At R n x) :
    stitch P t.val = ((P x).val t).val := by
  let he : ∃ y, place R t.val = some y := ⟨x,t.property⟩
  rw [stitch,dite_eq_left he]
  have hu (y : V) (hy : place R t.val = some y) :
      ((P y).val ⟨t.val,hy⟩).val = ((P x).val t).val := by
    have hc : y = x := Option.some.inj (hy.symm.trans t.property)
    subst y
    rfl
  exact hu _ _

theorem stitch_ne {x : V} (t : At R n x) : stitch P t.val ≠ t.val := by
  rw [stitch_at]
  exact fun h => (P x).property.2 t (Subtype.ext h)

theorem stitch_invol : Function.Involutive (stitch P) := by
  intro h
  cases he : place R h with
  | none => rw [stitch_none P he,stitch_none P he]
  | some x =>
    let t : At R n x := ⟨h,he⟩
    change stitch P (stitch P t.val) = t.val
    rw [stitch_at,stitch_at,(P x).property.1]

def diagram : Segment.Diagram (Half n) where
  rev := other_invol.toPerm _
  pair := (stitch_invol P).toPerm _
  rev_invol := other_invol
  pair_invol := stitch_invol P
  rev_ne := other_ne

theorem tip_iff (h : Half n) : (diagram P).pair h = h ↔ place R h = none := by
  refine ⟨fun hp => ?_,stitch_none P⟩
  cases he : place R h with
  | none => rfl
  | some x => exact (stitch_ne P (x := x) ⟨h,he⟩ hp).elim

def plain (a : Bits n) := ∀ x, Compatible (pointing R a x) (P x)

theorem fits_iff (a : Bits n) : (diagram P).Fits (orient a) ↔ plain P a := by
  refine ⟨fun he x t => ?_,fun he => ⟨orient_other a,fun h hh => ?_⟩⟩
  · have ht := he.2 t.val (stitch_ne P t)
    change orient a (stitch P t.val) = _ at ht
    rw [stitch_at] at ht
    exact ht
  cases hv : place R h with
  | none => exact (hh (stitch_none P hv)).elim
  | some x =>
    let t : At R n x := ⟨h,hv⟩
    change orient a (stitch P t.val) = _
    rw [stitch_at]
    exact he x t

theorem reconstruct (c : (diagram P).Orientation) :
    orient (n := n) (fun i => c.val (i,true)) = c.val := by
  funext h
  obtain ⟨i,b⟩ := h
  cases b
  · exact (c.property.1 (i,true)).symm
  rfl

def orientations :
    {a : Bits n // plain P a} ≃ (diagram P).Orientation where
  toFun a := ⟨orient a.val,(fits_iff P _).mpr a.property⟩
  invFun c := ⟨fun i => c.val (i,true),(fits_iff P _).mp (by
    rw [reconstruct P c]
    exact c.property)⟩
  left_inv _ := rfl
  right_inv c := Subtype.ext (reconstruct P c)

variable [Fintype E] [Fintype V] [DecidableEq V]

def dimension : ℝ := Fintype.card (diagram P).Orientation

theorem dimension_pos : 0 < dimension P := by
  let := (diagram P).exists_orientation
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem dimension_eq : dimension P = (2:ℝ)^Fintype.card (diagram P).Piece := by
  let G := diagram P
  choose r hr using G.piece_surjective
  rw [dimension,Fintype.card_congr (G.valuesEquiv r hr G.reference),
    Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]

theorem dimension_sum : dimension P =
    ∑ a : Bits n, if plain P a then (1:ℝ) else 0 := by
  rw [dimension,← Fintype.card_congr (orientations P),Fintype.card_subtype,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 450000 in
theorem zero_count (n : E ⊕ V → ℕ) (R : Rotor V E) :
    (∑ P : Stitch (At R n), dimension P) = denominator (At R n) 0 * copies R n 0 := by
  simp_rw [dimension_sum]
  rw [Finset.sum_comm,copies,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ht (x : V) : (∑ p : Pairing (At R n x),
      if Compatible (pointing R a x) p then (1:ℝ) else 0) =
      if flux R a x = 0 then localFactor (At R n x) 0 else 0 := by
    simp only [← local_flux,← balanced_iff_sum_zero]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype]
    split
    · next h => rw [card_matching h,localFactor,Nat.add_zero]
    · next h =>
      have hz : Fintype.card (Matching (pointing R a x)) = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun p => h (balanced_of_compatible p.property)⟩
      exact_mod_cast hz
  have he := Finset.prod_univ_sum (fun x => Finset.univ (α := Pairing (At R n x)))
    (fun x p => if Compatible (pointing R a x) p then (1:ℝ) else 0)
  simp_rw [ht] at he
  simp only [Fintype.piFinset_univ,Fintype.prod_ite_zero,Finset.prod_const_one] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · refine Finset.sum_congr rfl fun p _ => ?_
    exact ite_cond_congr rfl
  · rw [mul_ite,mul_one,mul_zero]
    exact ite_cond_congr (by simp [accepts])

section Count

variable (R : Rotor V E)

def positions (n : E ⊕ V → ℕ) (k : V → ℕ) (b : V → Bool)
    (P : Stitch (At R n)) (e : Marks (At R n) P k) : ℝ :=
  ∑ a : Bits n, if legal (At R n) k (pointing R a) b P e then 1 else 0

set_option maxHeartbeats 450000 in
theorem position_count (n : E ⊕ V → ℕ) (k : V → ℕ) (b : V → Bool) :
    (∑ P : Stitch (At R n), ∑ e : Marks (At R n) P k, positions R n k b P e) =
      denominator (At R n) k * copies R n (fun x => source (k x) (b x)) := by
  unfold positions
  have he (P : Stitch (At R n)) :
      (∑ e : Marks (At R n) P k, ∑ a : Bits n,
        if legal (At R n) k (pointing R a) b P e then (1:ℝ) else 0) =
      ∑ a : Bits n, ∑ e : Marks (At R n) P k,
        if legal (At R n) k (pointing R a) b P e then 1 else 0 := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm,copies,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (product_count (At R n) k (pointing R a) b).trans (by
    simp only [local_flux]
    rw [mul_ite,mul_one,mul_zero]
    exact ite_cond_congr rfl)

end Count

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
