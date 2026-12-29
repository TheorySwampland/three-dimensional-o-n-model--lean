module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Walk
import Mathlib.Data.List.OfFn

/-! Place each signed displacement on one bond of one time half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open scoped Kronecker Matrix

variable {I J S R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Insert a marked vertical bond at offset t. The first bond has offset zero. -/
def mark (K Z : Matrix I I ℂ) (t i : ℕ) : Matrix I I ℂ :=
  if i = t then Z else K

def marked (K Z : Matrix I I ℂ) (t n : ℕ) : Matrix I I ℂ :=
  (List.ofFn (fun i : Fin n => mark K Z t i.val)).prod

private theorem marked_out (K Z : Matrix I I ℂ) {t n : ℕ} (h : n ≤ t) :
    marked K Z t n = K^n := by
  simp only [marked, mark, show ∀ i : Fin n, i.val ≠ t from fun i => (i.isLt.trans_le h).ne,
    ↓reduceIte,List.ofFn_const,List.prod_replicate]

private theorem marked_in (K Z : Matrix I I ℂ) {t n : ℕ} (h : t < n) :
    marked K Z t n = K^t * Z * K^(n-t-1) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero =>
      simp only [marked,mark,List.ofFn_succ,List.prod_cons,Fin.val_zero,Fin.val_succ,
        Nat.add_one_ne_zero, ↓reduceIte,List.ofFn_const,List.prod_replicate,
        pow_zero,Matrix.one_mul,Nat.sub_zero,Nat.add_sub_cancel]
    | succ t =>
      have he : marked K Z (t+1) (n+1) = K * marked K Z t n := by
        simp only [marked, mark, List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ,
          Nat.zero_ne_add_one, ↓reduceIte, Nat.succ.injEq]
      rw [he,ih (by omega),pow_succ',show n+1-(t+1) = n-t by omega]
      simp only [mul_assoc]

/-- Locate the single insertion on the earlier half, or the later half
in reversed time. Zero displacement belongs to the later half. -/
def early (L : ℕ) (j : ℤ) := if 0 < j then 2*(L-j.natAbs) else 2*L

def late (L : ℕ) (j : ℤ) := if 0 < j then 2*L else 2*(L-j.natAbs)-1

theorem marked_trial (K X Y : Matrix I I ℂ) (hK : Kᵀ = K) (hc : Commute X Y)
    {L : ℕ} {j : ℤ} (hj : j.natAbs < L) :
    marked K (X*K) (early L j) (2*L) * Y *
      (marked K (X*K)ᵀ (late L j) (2*L))ᵀ =
    if 0 ≤ j then K^(2*(L-j.natAbs))*X*K^(2*j.natAbs)*Y*K^(2*L)
    else K^(2*L)*Y*K^(2*j.natAbs)*X*K^(2*(L-j.natAbs)) := by
  by_cases h : 0 < j
  · rw [early,late,ite_eq_left h,ite_eq_left h,marked_in _ _ (by omega),marked_out _ _ le_rfl,
      transpose_pow,hK,ite_eq_left h.le]
    have he : 2*j.natAbs = 2*L-2*(L-j.natAbs)-1+1 := by omega
    rw [he,pow_succ']
    simp only [mul_assoc]
  · rw [early,late,ite_eq_right h,ite_eq_right h,marked_out _ _ le_rfl,marked_in _ _ (by omega),
      transpose_mul,transpose_mul,transpose_pow,transpose_pow,transpose_transpose,hK,
      show 2*L-(2*(L-j.natAbs)-1)-1 = 2*j.natAbs by omega]
    have hm : K^(2*(L-j.natAbs)) = K * K^(2*(L-j.natAbs)-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    trans K^(2*L)*Y*K^(2*j.natAbs)*X*K^(2*(L-j.natAbs))
    · rw [hm]
      simp only [mul_assoc]
    split
    · have hz : j = 0 := by omega
      subst j
      simp only [Int.natAbs_zero,mul_zero,pow_zero,Nat.sub_zero,Matrix.mul_one]
      rw [mul_assoc (K^(2*L)) Y X,mul_assoc (K^(2*L)) X Y,hc.eq]
    · rfl

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
