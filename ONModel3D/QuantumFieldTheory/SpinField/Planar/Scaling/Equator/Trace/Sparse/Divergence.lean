module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Charge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The centered divergence of a column of spin readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

abbrev Column := Fin 3 → Observable

def Ready (U : Column) : Prop := ∀ i, Localized (U i)

def centeredStep (i : Fin 3) (X : Observable) : Observable :=
  shift (step 0) (incr (step i) X) + shift (step 0 - step i) (incr (step i) X)

/-- The common one-layer translation keeps each centered difference
in the closed upper half-space. -/
def divergence (U : Column) : Observable := ∑ i, centeredStep i (U i)

variable {U V : Column}

theorem Localized.centeredStep (hx : Localized X) (i : Fin 3) :
    Localized (centeredStep i X) := by
  apply Localized.add
  · exact (hx.step i).move (by simp [Difference.step])
  exact (hx.step i).move (by by_cases hi : 0 = i <;> simp [Difference.step,hi])

theorem Ready.local_divergence (hu : Ready U) : Localized (divergence U) :=
  Localized.sum fun i _ => (hu i).centeredStep i

theorem centeredStep_formula (i : Fin 3) (X : Observable) :
    centeredStep i X = shift (step 0 + step i) X - shift (step 0 - step i) X := by
  simp only [centeredStep,incr,shift_sub,shift_shift,sub_add_cancel]
  abel

theorem divergence_smul (a : ℝ) (U : Column) : divergence (a • U) = a • divergence U := by
  simp only [divergence,centeredStep_formula,Pi.smul_apply,
    QFTInfra.LatticeMaximalCorrelation.shift_smul,smul_sub,Finset.smul_sum]

theorem divergence_sub (U V : Column) :
    divergence (U-V) = divergence U - divergence V := by
  simp only [divergence,centeredStep_formula,Pi.sub_apply,shift_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  abel

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem forward (hx : Localized X) {u : Site} (hu : 0 ≤ u 0) (k : ℕ) :
    size ν k (shift u X) ≤ size ν k X := by
  rw [size_shift hν hx (l := k + (u 0).toNat) (by omega)]
  exact size_anti hν hx (Nat.le_add_right _ _)

theorem centered_bound (hx : Localized X) (i : Fin 3) (k : ℕ) :
    size ν k (centeredStep i X) ≤ 2 * size ν k (incr (step i) X) := by
  have h₀ : 0 ≤ step 0 0 := by simp [Difference.step]
  have h₁ : 0 ≤ (step 0 - step i) 0 := by
    by_cases hi : 0 = i <;> simp [Difference.step,hi]
  rw [two_mul]
  exact (size_add hν ((hx.step i).move h₀) ((hx.step i).move h₁) k).trans
    (add_le_add (forward hν (hx.step i) h₀ k) (forward hν (hx.step i) h₁ k))

theorem divergence_le (hu : Ready U) (d : ℕ) :
    (3*d:ℝ) * size ν (2 * gap d) (divergence U) ≤
      6 * ∑ i, slope ν d i (U i) := by
  have h₁ := (size_sum hν (s := Finset.univ) (f := fun i => centeredStep i (U i))
    (fun i _ => (hu i).centeredStep i) (2*gap d)).trans
      (Finset.sum_le_sum fun i _ => centered_bound hν (hu i) i _)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (3*d:ℝ))).trans ?_
  unfold slope
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem divergence_sq (hu : Ready U) (d : ℕ) :
    ((3*d:ℝ) * size ν (2 * gap d) (divergence U))^2 ≤
      108 * ∑ i, (slope ν d i (U i))^2 := by
  have h₂ := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => slope ν d i (U i))
  rw [Finset.card_univ,Fintype.card_fin] at h₂
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (size_nonneg ..))
    (divergence_le hν hu d) 2).trans ?_
  rw [mul_pow]
  push_cast at h₂
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
