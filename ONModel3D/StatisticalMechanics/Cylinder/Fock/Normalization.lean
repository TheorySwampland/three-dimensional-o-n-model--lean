module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Translation
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Definition
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

/-! At the identity and zero translation the determinant normalization is the shape constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N L : ℕ+} {r : ℕ} {τ : Momentum → ℂ}

theorem W_one (N : ℕ+) : W (1 : H N) = 1 := by
  ext i j
  rw [W_apply]
  change (((1 : Matrix (Fin N) (Fin N) ℝ) i.val j.val : ℝ) : ℂ) = _
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.one_apply, Matrix.one_apply, ite_eq_right h,
      ite_eq_right (Subtype.val_injective.ne h), Complex.ofReal_zero]

theorem axis_card (N : ℕ+) : Fintype.card (Axis N) = N.val - 1 := by
  have h : univ.filter (fun i : Fin N => 0 < i) = Ioi (0 : Fin N) := by ext i; simp
  unfold Axis
  rw [Fintype.card_subtype, h, Fin.card_Ioi, Fin.val_zero, Nat.sub_zero]

theorem summable_log (hr : 0 < r) :
    Summable (fun k => Real.log (1 - Real.exp (-(r : ℝ) * Shape.omega k))) := by
  have hp : 0 < (r : ℝ) * (2 * Real.pi) := by positivity
  have h := Real.summable_log_one_add_of_summable (Energy.summable_modes hp).neg
  simpa only [Shape.omega, neg_mul, mul_assoc, sub_eq_add_neg] using h

theorem untwisted_factor (N : ℕ+) (r : ℕ) (k : Mode) :
    (1 - fugacity r (fun _ => 1) k • W (1 : H N)).det⁻¹ =
      ((((1 - Real.exp (-(r : ℝ) * Shape.omega k)) ^ (N.val - 1))⁻¹ : ℝ) : ℂ) := by
  rw [W_one]
  have he (c : ℂ) : (1 : Matrix (Axis N) (Axis N) ℂ) - c • 1 = (1 - c) • 1 := by
    rw [sub_smul, one_smul]
  rw [he, Matrix.det_smul, Matrix.det_one, mul_one, axis_card]
  simp [fugacity, Shape.omega]

theorem partition_one (N : ℕ+) (hr : 0 < r) :
    partition r (fun _ => 1) (1 : H N) = (Real.exp (Shape.d N * Shape.B r) : ℂ) := by
  let f (k : Mode) := 1 - Real.exp (-(r : ℝ) * Shape.omega k)
  have hp (k : Mode) : 0 < f k := by
    have hk := lt_of_lt_of_le zero_lt_one (Energy.length_ge k)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hr))
        (show 0 < Shape.omega k by unfold Shape.omega; positivity)))
  let x := ∑' k, Real.log (f k)
  have hx : HasProd f (Real.exp x) :=
    Real.hasProd_of_hasSum_log hp (summable_log hr).hasSum
  have hh : ((Real.exp x) ^ (N.val - 1))⁻¹ = Real.exp (Shape.d N * Shape.B r) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    rw [Nat.cast_sub N.pos, Nat.cast_one]
    change -(((N.val : ℝ) - 1) * x) = ((N.val : ℝ) - 1) / 2 * (-2 * x)
    ring
  have h := ((hx.pow (N.val - 1)).inv₀ (by positivity)).map Complex.ofRealHom
    Complex.continuous_ofReal
  rw [hh] at h
  simp only [partition, untwisted_factor]
  exact h.tprod_eq

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
