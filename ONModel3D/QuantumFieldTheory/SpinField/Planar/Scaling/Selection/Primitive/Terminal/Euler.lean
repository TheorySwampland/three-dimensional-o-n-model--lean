module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.System
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-! Weighted Euler derivatives on the two-parameter series ring.
Restriction to s = c t^(N+1) carries the weighted derivative to
the ordinary Euler derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries

def entry (r : Degree) (p : Plane) := coeff r.2 (coeff r.1 p)

theorem entry_ext {p q : Plane} (h : ∀ r, entry r p = entry r q) : p = q :=
  PowerSeries.ext fun j => PowerSeries.ext fun k => h (j,k)

theorem entry_mul (r : Degree) (p q : Plane) :
    entry r (p*q) = ∑ d ∈ Finset.Iic r, entry (r-d) p * entry d q := by
  have ht (m : ℕ) : Finset.Iic m = Finset.range (m+1) := by
    ext k
    rw [Finset.mem_Iic,Finset.mem_range,Nat.lt_succ_iff]
  rw [entry,mul_comm p q,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_sum,Finset.Iic_prod_def,ht,ht,Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

def grade (w : Degree → ℂ) (p : Plane) : Plane :=
  PowerSeries.mk fun j => PowerSeries.mk fun k => w (j,k) * entry (j,k) p

theorem entry_grade (w : Degree → ℂ) (p : Plane) (r : Degree) :
    entry r (grade w p) = w r * entry r p := by
  rw [entry,grade,coeff_mk,coeff_mk]

def orderAt (N : ℕ) (r : Degree) : ℂ := r.2 + r.1 * (N+1:ℂ)

theorem orderAt_ne_zero (N : ℕ) {r : Degree} (hr : r ≠ 0) : orderAt N r ≠ 0 := by
  have h : r.2+r.1*(N+1) ≠ 0 := by
    intro he
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp he
    exact hr (Prod.ext ((mul_eq_zero.mp h₂).resolve_right (Nat.succ_ne_zero N)) h₁)
  simpa only [orderAt,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    (Nat.cast_ne_zero.mpr h : ((r.2+r.1*(N+1) : ℕ) : ℂ) ≠ 0)

theorem coeff_euler {A : Type} [CommRing A] (d : ℕ) (x : PowerSeries A) :
    coeff d (X * derivative x) = (d : A) * coeff d x := by
  cases d with
  | zero => rw [mul_comm,coeff_zero_mul_X,Nat.cast_zero,zero_mul]
  | succ d =>
    rw [← pow_one (X : PowerSeries A),coeff_X_pow_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem diagonal_grade (N : ℕ) (c : ℂ) (p : Plane) :
    diagonal N c (grade (orderAt N) p) = X * derivative (diagonal N c p) := by
  apply PowerSeries.ext
  intro d
  rw [coeff_euler,coeff_diagonal,coeff_diagonal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (N+1)*j ≤ d
  · have hd : orderAt N (j,d-(N+1)*j) = d := by
      simp only [orderAt,Nat.cast_sub hj,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    rw [ite_eq_left hj,ite_eq_left hj,← mul_assoc,
      show coeff (d-(N+1)*j) (coeff j (grade (orderAt N) p)) = _ from
        entry_grade _ _ (j,d-(N+1)*j),hd]
    rfl
  rw [ite_eq_right hj,ite_eq_right hj,zero_mul,mul_zero]

theorem transverse_grade (p : Plane) :
    grade (fun r => r.1) p = X * derivative p := by
  apply entry_ext
  intro r
  rw [entry_grade,entry,entry,coeff_euler]
  change (r.1:ℂ) * _ = coeff r.2 ((r.1:Series) * coeff r.1 p)
  rw [← map_natCast (C (R := ℂ)),coeff_C_mul]

theorem base_grade (p : Plane) :
    constantCoeff (grade (orderAt 0) p) = X * derivative (constantCoeff p) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_euler,← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
    show coeff k (coeff 0 (grade (orderAt 0) p)) = _ from entry_grade _ _ (0,k)]
  simp [orderAt,entry]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
