module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Smooth
import Mathlib.Tactic.LinearCombination

/-! The products of two readings in the square of center/triangular.md, (1), moderate.md,
section 四. The square of the sum of the readings is at least the sum of the products
`cross`, and the mean of the product of two different coordinates is minus the mean of
`mix`, if at every point one of the two functions does not read the other coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

variable {I C : Type} [Fintype I]

namespace Data

variable (D : Data I C)

/-- The reading of the two-point functions which belongs to `flux`. -/
def fluxTwo (x : I) (κ : I × C) (w w' : Table I C → ℝ) (z : Table I C) : ℝ :=
  -(D.two x κ.1 z * w' z + w z * D.sourceTwo x κ z)

/-- The part of the reading from the field. -/
def pull (κ : I × C) (w : Table I C → ℝ) (z : Table I C) : ℝ := D.field κ.1 * z κ * w z

/-- The factor of the magnetization of the site `x` in the reading. -/
def gain [DecidableEq I] (κ : I × C) (w w' : Table I C → ℝ) (x : I) (z : Table I C) : ℝ :=
  (if x = κ.1 then w' z + w z * D.drift κ z else 0) - D.link κ.1 x * z κ * w z

/-- The product of the readings of two coordinates. -/
def cross [DecidableEq I] (κ l : I × C) (a a' b b' : Table I C → ℝ) (z : Table I C) : ℝ :=
  D.pull κ a z * D.flux l b b' z - ∑ x, D.gain κ a a' x z * D.fluxTwo x l b b' z

/-- Minus the mean product of two different coordinates. -/
def mix [DecidableEq C] (κ l : I × C) (a b : Table I C → ℝ) (z : Table I C) : ℝ :=
  if κ.2 = l.2 then D.link κ.1 l.1 * D.two κ.1 l.1 z * (a z * b z) else 0

/-- Tame with mean zero. -/
structure Null (f : Table I C → ℝ) : Prop where
  tame : Tame f
  zero : ∫ z, f z ∂D.law = 0

end Data

variable [DecidableEq I] [DecidableEq C] {D : Data I C}

section Algebra

variable (κ l : I × C) (a a' b b' : Table I C → ℝ) (z : Table I C)

omit [DecidableEq C] in
theorem Data.flux_eq :
    D.flux κ a a' z = D.pull κ a z - ∑ x, D.mag x z * D.gain κ a a' x z := by
  have : ∑ x, D.mag x z * (D.link κ.1 x * z κ * a z) =
      z κ * a z * ∑ x, D.link κ.1 x * D.mag x z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Data.flux, Data.source, Data.pull, Data.gain, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, this]
  ring

theorem Data.Valid.fluxTwo_eq (hD : D.Valid) (x : I) :
    D.fluxTwo x κ a a' z =
      D.pull κ a z * D.mag x z - ∑ y, D.two x y z * D.gain κ a a' y z := by
  have : ∑ y, D.two x y z * (D.link κ.1 y * z κ * a z) =
      z κ * a z * ∑ y, D.link κ.1 y * D.two x y z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have _ := hD.two_comm
  simp only [Data.fluxTwo, Data.sourceTwo, Data.pull, Data.gain, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    this]
  ring

theorem Data.Valid.cross_eq (hD : D.Valid) :
    D.cross κ l a a' b b' z = D.pull κ a z * D.pull l b z
      - D.pull κ a z * ∑ x, D.mag x z * D.gain l b b' x z
      - D.pull l b z * ∑ x, D.mag x z * D.gain κ a a' x z
      + ∑ x, ∑ y, D.gain κ a a' x z * D.gain l b b' y z * D.two x y z := by
  have h1 : ∑ x, D.gain κ a a' x z * (D.pull l b z * D.mag x z) =
      D.pull l b z * ∑ x, D.mag x z * D.gain κ a a' x z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ x, D.gain κ a a' x z * ∑ y, D.two x y z * D.gain l b b' y z =
      ∑ x, ∑ y, D.gain κ a a' x z * D.gain l b b' y z * D.two x y z := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Data.cross, D.flux_eq l, hD.fluxTwo_eq l, mul_sub, Finset.sum_sub_distrib, h1, h2]
  ring

theorem Data.Valid.cross_comm (hD : D.Valid) :
    D.cross κ l a a' b b' z = D.cross l κ b b' a a' z := by
  have : ∑ x, ∑ y, D.gain κ a a' x z * D.gain l b b' y z * D.two x y z =
      ∑ x, ∑ y, D.gain l b b' x z * D.gain κ a a' y z * D.two x y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hD.two_comm y x]
    ring
  rw [hD.cross_eq, hD.cross_eq, this]
  ring

theorem Data.Valid.mix_comm (hD : D.Valid) : D.mix κ l a b z = D.mix l κ b a z := by
  simp only [Data.mix, hD.link_comm κ.1, hD.two_comm κ.1, eq_comm (a := κ.2), mul_comm (a z)]

omit [DecidableEq C] in
theorem Data.cross_mul (e : Table I C → ℝ) :
    D.cross κ l (fun z => e z * a z) (fun z => e z * a' z) b b' z =
      e z * D.cross κ l a a' b b' z := by
  simp only [Data.cross, mul_sub, Finset.mul_sum]
  congr 1
  · simp only [Data.pull]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Data.gain]
    split_ifs <;> ring

omit [Fintype I] [DecidableEq I] in
theorem Data.mix_mul (e : Table I C → ℝ) :
    D.mix κ l (fun z => e z * a z) b z = e z * D.mix κ l a b z := by
  simp only [Data.mix]
  split_ifs <;> ring

end Algebra

/-- The square of the sum of the readings. -/
theorem Data.Valid.sum_cross_le [Fintype C] (hD : D.Valid)
    (w w' : I × C → Table I C → ℝ) (z : Table I C) :
    ∑ κ, ∑ l, D.cross κ l (w κ) (w' κ) (w l) (w' l) z ≤
      (∑ κ, D.flux κ (w κ) (w' κ) z) ^ 2 := by
  have hg : ∑ κ, ∑ x, D.mag x z * D.gain κ (w κ) (w' κ) x z =
      ∑ x, (∑ κ, D.gain κ (w κ) (w' κ) x z) * D.mag x z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have ht : ∑ κ, ∑ l, ∑ x, ∑ y,
      D.gain κ (w κ) (w' κ) x z * D.gain l (w l) (w' l) y z * D.two x y z =
      ∑ x, ∑ y, (∑ κ, D.gain κ (w κ) (w' κ) x z) * (∑ κ, D.gain κ (w κ) (w' κ) y z) *
        D.two x y z := by
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_))))
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  have h := hD.two_le z fun x => ∑ κ, D.gain κ (w κ) (w' κ) x z
  rw [← ht, ← hg] at h
  simp only [hD.cross_eq, D.flux_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
