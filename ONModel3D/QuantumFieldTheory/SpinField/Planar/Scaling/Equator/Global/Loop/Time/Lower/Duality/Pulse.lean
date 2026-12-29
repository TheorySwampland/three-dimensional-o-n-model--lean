module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Cycle
import Mathlib.Tactic.Ring

/-! The four physical displacements in the open angular cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker Matrix.Norms.L2Operator

namespace Side

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)
    {m l L : ℕ}

/-- The paired value carried by a single bond of a half path. -/
def bondPair (U : Spins d n) (a b : ℕ) (i : ℕ) : Matrix (d.Tables n) (d.Tables n) ℂ :=
  mark (step d n) U a i ⊗ₖ (mark (step d n) U b i).map (starRingEnd ℂ)

/-- The two physical copies are read together, with the second one conjugated. -/
def pulse (read : d.SpinTable n → d.SpinTable n → ℂ)
    (L : ℕ) (j r s t : ℤ) (i : ℕ) (u v : d.Tables n) : ℂ :=
  ((if (i:ℤ) = 2*(L:ℤ)-2*j then read u.1 v.1 else 1) *
    star (if (i:ℤ) = 2*(L:ℤ)-2*r then read u.2 v.2 else 1)) *
  (star (if (i:ℤ) = 6*(L:ℤ)-1+2*s then read v.1 u.1 else 1) *
    (if (i:ℤ) = 6*(L:ℤ)-1+2*t then read v.2 u.2 else 1))

private theorem step_eq (u v : d.SpinTable n) :
    step d n u v = (vertical d n u v : ℂ) := rfl

private theorem base_symm (u v : d.Tables n) : base d n v u = base d n u v := by
  have h : (vertical d n)ᵀ = vertical d n := by
    rw [vertical,transpose_mul,transpose_transpose]
  exact congrArg₂ (· * ·) (congrArg (fun A => A u.1 v.1) h) (congrArg (fun A => A u.2 v.2) h)

private theorem loaded_turn (read : d.SpinTable n → d.SpinTable n → ℂ) :
    (loaded d n read)ᵀ = loaded d n (fun u v => read v u) := by
  ext u v
  exact congrArg (· * read v u) (congrArg (fun A => A u v) (step_symm d n))

private theorem bondPair_apply (read : d.SpinTable n → d.SpinTable n → ℂ)
    (a b i : ℕ) (u v : d.Tables n) :
    bondPair d n (loaded d n read) a b i u v =
      (base d n u v : ℂ) *
      ((if i = a then read u.1 v.1 else 1) * star (if i = b then read u.2 v.2 else 1)) := by
  simp only [bondPair,mark,base,Matrix.kroneckerMap_apply,Matrix.map_apply,starRingEnd_apply]
  split_ifs <;> simp only [loaded,Matrix.of_apply,step_eq,Complex.ofReal_mul,star_mul,
    Complex.star_def,Complex.conj_ofReal,star_one,mul_one,one_mul] <;> ring

private theorem earlier {j : ℤ} {i : ℕ} (hj : j.natAbs < L) (hi : i < 2*L) :
    i = early L j ↔ (i:ℤ) = 2*(L:ℤ)-2*j := by
  unfold early
  split <;> omega

private theorem later {j : ℤ} {i : ℕ} (hj : j.natAbs < L) (hi : i < 2*L) :
    2*L-1-i = late L j ↔ (2*L+i : ℕ) = 2*(L:ℤ)-2*j := by
  unfold late
  split <;> omega

private theorem earlier' {j : ℤ} {i : ℕ} (hj : j.natAbs < L) (hi : i < 2*L) :
    2*L-1-i = early L j ↔ ((2*L+2*L+(2*L+i) : ℕ):ℤ) = 6*(L:ℤ)-1+2*j := by
  unfold early
  split <;> omega

private theorem later' {j : ℤ} {i : ℕ} (hj : j.natAbs < L) (hi : i < 2*L) :
    i = late L j ↔ ((2*L+2*L+i : ℕ):ℤ) = 6*(L:ℤ)-1+2*j := by
  unfold late
  split <;> omega

private theorem first_pair (read : d.SpinTable n → d.SpinTable n → ℂ)
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L)
    {i : ℕ} (hi : i < 2*L) (u v : d.Tables n) :
    bondPair d n (loaded d n read) (early L j) (early L r) i u v =
      (base d n u v : ℂ) * pulse d n read L j r s t i u v := by
  rw [bondPair_apply,pulse]
  simp only [earlier hj hi, earlier hr hi, show (i:ℤ) ≠ 6*(L:ℤ)-1+2*s by omega,
    show (i:ℤ) ≠ 6*(L:ℤ)-1+2*t by omega, ↓reduceIte,star_one,mul_one]

private theorem second_pair (read : d.SpinTable n → d.SpinTable n → ℂ)
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L)
    {i : ℕ} (hi : i < 2*L) (u v : d.Tables n) :
    bondPair d n (loaded d n read)ᵀ (late L j) (late L r) (2*L-1-i) v u =
      (base d n u v : ℂ) * pulse d n read L j r s t (2*L+i) u v := by
  rw [loaded_turn,bondPair_apply,base_symm,pulse]
  simp only [later hj hi, later hr hi, show ((2*L+i:ℕ):ℤ) ≠ 6*(L:ℤ)-1+2*s by omega,
    show ((2*L+i:ℕ):ℤ) ≠ 6*(L:ℤ)-1+2*t by omega, ↓reduceIte,star_one,mul_one]

private theorem third_pair (read : d.SpinTable n → d.SpinTable n → ℂ)
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L)
    {i : ℕ} (hi : i < 2*L) (u v : d.Tables n) :
    star (bondPair d n (loaded d n read)ᵀ (late L s) (late L t) i u v) =
      (base d n u v : ℂ) * pulse d n read L j r s t (2*L+2*L+i) u v := by
  rw [loaded_turn,bondPair_apply,pulse]
  simp only [later' hs hi,later' ht hi,show ((2*L+2*L+i:ℕ):ℤ) ≠ 2*(L:ℤ)-2*j by omega,
    show ((2*L+2*L+i:ℕ):ℤ) ≠ 2*(L:ℤ)-2*r by omega,↓reduceIte,star_one,one_mul,
    star_mul,starRingEnd_self_apply,Complex.star_def,Complex.conj_ofReal]
  ring

private theorem fourth_pair (read : d.SpinTable n → d.SpinTable n → ℂ)
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L)
    {i : ℕ} (hi : i < 2*L) (u v : d.Tables n) :
    star (bondPair d n (loaded d n read) (early L s) (early L t) (2*L-1-i) v u) =
      (base d n u v : ℂ) * pulse d n read L j r s t (2*L+2*L+(2*L+i)) u v := by
  rw [bondPair_apply,base_symm,pulse]
  simp only [earlier' hs hi,earlier' ht hi,show ((2*L+2*L+(2*L+i):ℕ):ℤ) ≠ 2*(L:ℤ)-2*j by omega,
    show ((2*L+2*L+(2*L+i):ℕ):ℤ) ≠ 2*(L:ℤ)-2*r by omega,↓reduceIte,star_one,one_mul,
    star_mul,starRingEnd_self_apply,Complex.star_def,Complex.conj_ofReal]
  ring

/-- The two copies and the two time slots put their marks at the exact
physical integer times, including the shift by one on reversal. -/
theorem pulse_sequence (read : d.SpinTable n → d.SpinTable n → ℂ)
    (hl : l+1 = 2*L) (h : m = l+1+(l+1)+(l+1+(l+1)))
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L) :
    let U := loaded d n read
    Quarter.sequence h
      (fun i => bondPair d n U (early L j) (early L r) i.val)
      (fun i => bondPair d n Uᵀ (late L j) (late L r) i.val)
      (fun i => bondPair d n Uᵀ (late L s) (late L t) i.val)
      (fun i => bondPair d n U (early L s) (early L t) i.val) =
      fun i : Fin m => Matrix.of fun u v =>
        (base d n u v : ℂ) * pulse d n read L j r s t i.val u v := by
  subst m
  funext i
  ext u v
  simp only [Quarter.sequence,Quarter.chain,Fin.cast_refl,id_eq,Matrix.of_apply]
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact first_pair d n read hj hr hs ht (i.isLt.trans_eq hl) u v
    | right i =>
      rw [Fin.append_right,transpose_apply,
        show i.rev.val = l+1-1-i.val by rw [Fin.val_rev]; omega,
        Fin.val_castAdd,Fin.val_natAdd]
      have hp := second_pair d n read hj hr hs ht (i.isLt.trans_eq hl) u v
      rw [← hl] at hp
      exact hp
  | right i =>
    rw [Fin.append_right]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left,Matrix.map_apply,starRingEnd_apply,Fin.val_natAdd,Fin.val_castAdd]
      have hp := third_pair d n read hj hr hs ht (i.isLt.trans_eq hl) u v
      rw [← hl] at hp
      exact hp
    | right i =>
      rw [Fin.append_right,transpose_apply,Matrix.map_apply,starRingEnd_apply,
        show i.rev.val = l+1-1-i.val by rw [Fin.val_rev]; omega,
        Fin.val_natAdd,Fin.val_natAdd]
      have hp := fourth_pair d n read hj hr hs ht (i.isLt.trans_eq hl) u v
      rw [← hl] at hp
      exact hp

end Side

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
