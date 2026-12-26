module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Square
public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Vertical
import Mathlib.Tactic

/-! Lower each of the three periods directly, without an arithmetic divisibility restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

theorem combine {A B C : ℝ} {i j m n : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A^i ≤ B^j) (h' : B^m ≤ C^n) : A^(i*m) ≤ C^(j*n) := by
  rw [pow_mul, mul_comm j n, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hA i) h m).trans ?_
  rw [← pow_mul, mul_comm j m, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hB m) h' j

variable [Fintype P]

theorem cube (w : P → ℝ) (J : P → P → ℝ) (hJ : ∀ x y, J x y = J y x)
    [NeZero k] [NeZero l] [NeZero b] [NeZero r] (hk : r ≤ k) (hl : r ≤ l) (hb : r ≤ b)
    (her : Even r) (heb : Even b) :
    Z w J k l b ^ (r^3) ≤ Z w J r r r ^ (k*l*b) := by
  have h := combine (Z_nonneg w J k l b) (Z_nonneg w J r l b) (first w J l b hk) (second w J r b hl)
  rw [show r^3 = r*r*r by ring]
  exact combine (Z_nonneg w J k l b) (Z_nonneg w J r r b) h (third w J r r hJ hb her heb)

theorem trace_cube [DecidableEq P] (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    {R : ℕ+} [NeZero k] (hk : R.val ≤ k) (hl : R.val ≤ L.val) (her : Even R.val)
    (hel : Even L.val) :
    ((Diagonal.D L β x w)^k).trace ^ (R.val^3) ≤
      ((Diagonal.D R β x w)^R.val).trace ^ (k*L.val*L.val) := by
  rw [trace_Z, trace_Z]
  exact cube w (edge β x) (edge_symm β x) hk hl hl her hel

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
