module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Two anticommuting structures on the first 852 coordinates, a single plane,
and the interaction of neighbouring spins in a layer. The first structure
turns 426 orthogonal planes, continuity/smooth-charge.md, lines 83–92. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

/-- Consecutive coordinates are paired. -/
def planes (hN : 852 ≤ N.val) : Pairing N := pairs 426 hN

/-- Coordinates at distance two are paired inside blocks of four. -/
def blocks (hN : 852 ≤ N.val) : Pairing N := cross (r := 426) ⟨213, rfl⟩ hN

theorem planes_val (hN : 852 ≤ N.val) {c : Fin N} (h : c.val < 852) :
    ((planes hN).swap c).val = if c.val % 2 = 0 then c.val + 1 else c.val - 1 :=
  pairs_val (r := 426) hN h

theorem blocks_val (hN : 852 ≤ N.val) {c : Fin N} (h : c.val < 852) :
    ((blocks hN).swap c).val = if c.val % 4 < 2 then c.val + 2 else c.val - 2 :=
  cross_val (r := 426) ⟨213, rfl⟩ hN h

theorem planes_blocks_swap (hN : 852 ≤ N.val) (c : Fin N) :
    (planes hN).swap ((blocks hN).swap c) = (blocks hN).swap ((planes hN).swap c) :=
  pairs_cross_swap (r := 426) ⟨213, rfl⟩ hN c

theorem planes_blocks_sign (hN : 852 ≤ N.val) (c : Fin N) :
    (blocks hN).sign c * (planes hN).sign ((blocks hN).swap c) =
      -((planes hN).sign c * (blocks hN).sign ((planes hN).swap c)) :=
  pairs_cross_sign (r := 426) ⟨213, rfl⟩ hN c

theorem planes_sign_sq (hN : 852 ≤ N.val) (c : Fin N) :
    (blocks hN).sign c * (blocks hN).sign c = (planes hN).sign c * (planes hN).sign c :=
  pairs_sign_sq (r := 426) ⟨213, rfl⟩ hN c

/-- The pair of complex structures on the first 852 coordinates. -/
def quaternion (hN : 852 ≤ N.val) : Pair N := quaternionPair (r := 426) ⟨213, rfl⟩ hN

/-- One plane of two coordinates. -/
def plane {i j : Fin N} (hij : i ≠ j) : Pairing N where
  swap c := if c = i then j else if c = j then i else c
  sign c := if c = i then -1 else if c = j then 1 else 0
  involutive c := by
    by_cases h : c = i
    · subst c
      rw [ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_left rfl]
    · by_cases h' : c = j
      · subst c
        rw [ite_eq_right h, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h, ite_eq_right h']
  values c := by split_ifs <;> simp
  odd c := by
    by_cases h : c = i
    · subst c
      simp [hij.symm]
    · by_cases h' : c = j
      · subst c
        simp [h]
      · simp [h, h']
  fixed c h := by
    by_cases hi : c = i
    · rw [ite_eq_left hi] at h
      norm_num at h
    · by_cases hj : c = j
      · rw [ite_eq_right hi, ite_eq_left hj] at h
        norm_num at h
      · rw [ite_eq_right hi, ite_eq_right hj]

theorem plane_op {i j : Fin N} (hij : i ≠ j) (x : SpinSpace N) :
    (plane hij).turn.op x = WithLp.toLp 2 fun c => if c = i then -x j else if c = j then x i else 0 := by
  ext c
  rw [Pairing.turn_op]
  change (if c = i then (-1:ℝ) else if c = j then 1 else 0) * x (if c = i then j else if c = j then i else c) =
    if c = i then -x j else if c = j then x i else 0
  by_cases hi : c = i
  · simp only [hi, ite_true, neg_one_mul]
  · by_cases hj : c = j
    · simp only [hj, hij.symm, ite_true, ite_false, one_mul]
    · simp only [hi, hj, ite_false, zero_mul]

theorem plane_link {i j : Fin N} (hij : i ≠ j) (t : ℂ) (x y : SpinSpace N) :
    (plane hij).turn.link t x y = (⟪x, y⟫_ℝ : ℂ) +
      (Complex.cosh t - 1) * ((x i * y i + x j * y j : ℝ) : ℂ) +
      Complex.I * Complex.sinh t * ((x i * y j - x j * y i : ℝ) : ℂ) := by
  have h1 : ⟪(plane hij).turn.op x, (plane hij).turn.op y⟫_ℝ = x i * y i + x j * y j := by
    rw [plane_op, plane_op, Pairing.inner_eq_sum, Finset.sum_eq_add i j hij]
    · simp [hij.symm, add_comm]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  have h2 : ⟪x, (plane hij).turn.op y⟫_ℝ = x j * y i - x i * y j := by
    rw [plane_op, Pairing.inner_eq_sum, Finset.sum_eq_add i j hij]
    · simp [hij.symm]
      ring
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  rw [Turn.link, h1, h2]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
