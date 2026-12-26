module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Plane
import Mathlib.Tactic.Ring

/-! Moving a scaled generator through a transverse rotation costs
at most a constant times its angle. The bound also holds for the
commutator of a square with a Gaussian average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

variable {i j : Axis N}

def Bounded (hR : IsType R) (L : ℕ+) (K : ℝ) : Prop :=
  ∀ a b, ‖Y hR L a b‖ ≤ K

theorem Bounded.nonneg {hR : IsType R} (h : Bounded hR L K) : 0 ≤ K :=
  (norm_nonneg _).trans (h 0 0)

theorem left_contract {A : Op d} (hA : ‖A‖ ≤ 1) (B : Op d) : ‖A * B‖ ≤ ‖B‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

theorem right_contract {A : Op d} (hA : ‖A‖ ≤ 1) (B : Op d) : ‖B * A‖ ≤ ‖B‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hA)

variable {hR : IsType R}

theorem wave_change (hK : Bounded hR L K) (h : i ≠ j) (x : ℝ) :
    ‖Y hR L 0 i * wave R L j x - wave R L j x * Y hR L 0 i‖ ≤
      2 * K * (|x| / Real.sqrt L.val) := by
  let θ := x / Real.sqrt L.val
  have he : |θ| = |x| / Real.sqrt L.val := by
    rw [show θ = x / Real.sqrt L.val from rfl, abs_div, abs_of_pos (sqrt_pos L)]
  have hc : |Real.cos θ - 1| ≤ |θ| := by simpa using Real.abs_cos_sub_cos_le θ 0
  rw [wave_transport hR L h, ← mul_sub, ← he]
  refine (left_contract (wave_norm hR L j x) _).trans ?_
  have hd (A : Op d) : Real.cos θ • A - A = (Real.cos θ - 1) • A := by
    rw [sub_smul (Real.cos θ) 1 A, one_smul]
  rw [sub_right_comm, hd]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hc (hK 0 i) (norm_nonneg _) (abs_nonneg _))
    (mul_le_mul Real.abs_sin_le_abs (hK j i) (norm_nonneg _) (abs_nonneg _))).trans_eq ?_
  ring

theorem square_change (hK : Bounded hR L K) (h : i ≠ j) (x : ℝ) :
    ‖Y hR L 0 i ^ 2 * wave R L j x - wave R L j x * Y hR L 0 i ^ 2‖ ≤
      (4 * K^2 / Real.sqrt L.val) * |x| := by
  let A := Y hR L 0 i
  let U := wave R L j x
  let X := A * U - U * A
  have he : A ^ 2 * U - U * A ^ 2 = A * X + X * A := by
    unfold X
    rw [sq, mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]
    abel
  have hx : ‖X‖ ≤ 2 * K * (|x| / Real.sqrt L.val) := wave_change hK h x
  have hp := hK.nonneg
  change ‖A ^ 2 * U - U * A ^ 2‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le A X) (norm_mul_le X A)).trans ?_)
  rw [mul_comm ‖X‖]
  have hm := mul_le_mul (hK 0 i) hx (norm_nonneg _) hp
  exact (add_le_add hm hm).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
