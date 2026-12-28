module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! A fixed linear combination of real component words. The number
of legs and the total absolute coefficient mass are fixed before the
outer radius varies. The shape, distances and coefficients may vary
with that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision Filter NonGaussian Pairing QFTInfra.Foundation
open Reheat (profile)
open scoped Topology

/-- A weighted magnetic reading. The distances account for all close
pairs in the table. The coefficients include the change of basis from
real and imaginary coordinates. -/
structure Expansion (P : FieldLaw 2) (Δ : ℝ) (N : ℕ) (B v : ℝ) where
  n : ℕ
  size : n ≤ N
  y : Config 2 n
  d : Fin n → ℝ
  factors : Distances y d
  c : (Fin n → Fin 2) → ℝ
  cost : ∑ l, |c l| ≤ B
  value : v = (∏ i, d i ^ Δ) * ∑ l, c l * limit P l y

/-- A uniform upper bound on the cost of the contractions until the
prescribed maximum order. -/
def wickCost (N : ℕ) (C : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.range (N+1), |pairSum (fun _ _ : Fin n => C+1) Finset.univ|

theorem wickCost_pos (N : ℕ) (C : ℝ) : 0 < wickCost N C := by
  have hp : 0 ≤ ∑ n ∈ Finset.range (N+1), |pairSum (fun _ _ : Fin n => C+1) Finset.univ| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact add_pos_of_pos_of_nonneg zero_lt_one hp

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {t : ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {Δ C B v : ℝ} {N : ℕ}

theorem Expansion.bound (e : Expansion P Δ N B v)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hc : PairCost P Δ C) : |v| ≤ B * wickCost N C := by
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hp' : pairSum (fun _ _ : Fin e.n => C+1) Finset.univ ≤ wickCost N C := by
    refine (le_abs_self _).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
    exact Finset.single_le_sum (f := fun n => |pairSum (fun _ _ : Fin n => C+1) Finset.univ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le e.size))
  let w (i : Fin e.n) := e.d i ^ Δ
  have hw (i : Fin e.n) : 0 ≤ w i := Real.rpow_nonneg (e.factors.interval i).1.le _
  have he (l : Fin e.n → Fin 2) : |(∏ i, w i) * limit P l e.y| ≤ wickCost N C :=
    (weighted_limit hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated
      e.factors.injective w hw hC l (e.factors.cost hc)).trans hp'
  rw [e.value, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right e.cost (wickCost_pos N C).le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul_of_nonneg_left (he l) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
