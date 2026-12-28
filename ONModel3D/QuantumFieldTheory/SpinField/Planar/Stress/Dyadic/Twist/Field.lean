module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel and orthogonal phases of two external fields

The Ward identity for the turned legs identifies the angular curvature
with the transverse cross term at the combined parallel field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics Stiffness.Slab Real MeasureTheory
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J : E → ℝ} {a b : V → ℝ}

/-- The first field points along the first coordinate and the second along `j`. -/
def jointZ (u v : E → V) (J : E → ℝ) (a b : V → ℝ) (j : Fin (2 : ℕ+)) : ℝ :=
  LeeYang.partition fun σ => act (N := 2) 0 u v J a σ + LeeYang.projection (N := 2) b j σ

theorem jointZ_pos (u v : E → V) (J : E → ℝ) (a b : V → ℝ) (j : Fin (2 : ℕ+)) :
    0 < jointZ u v J a b j :=
  LeeYang.partition_pos ((continuous_act _ _ _ _ _).add (LeeYang.continuous_projection (N := 2) b j))

private def site (V : Type) : V ⊕ V → V := Sum.elim id id

private def turn (V : Type) : V ⊕ V → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)

private theorem total_pair [DecidableEq V] :
    legTotal (site V) (Sum.elim a b) = a + b := by
  funext x
  rw [legTotal, Finset.sum_filter, Fintype.sum_sum_type]
  simp [site]
  exact congrArg₂ (· + ·) (Fintype.sum_ite_eq' x a) (Fintype.sum_ite_eq' x b)

private theorem curvature_pair [DecidableEq V] :
    legCurvature (N := 2) 0 1 u v J (site V) (Sum.elim a b) (turn V)
      (legTotal (site V) (Sum.elim a b)) = cross u v J a b := by
  let H := kernel (N := 2) 0 1 u v J (a + b)
  have hswap : (∑ x, ∑ y, b x * a y * H x y) = ∑ x, ∑ y, a x * b y * H x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm (b y), show H y x = H x y from kernel_comm _ _]
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [legCurvature_eq (by decide), total_pair]
  simp [site, turn, Fintype.sum_sum_type]
  change (∑ x, ∑ y, a x * b y * H x y) + (∑ x, ∑ y, b x * a y * H x y) =
    2 * (∑ x, ∑ y, a x * b y * H x y)
  rw [hswap, two_mul]

private theorem norm_pair {z : ℂ} {j : Fin (2 : ℕ+)}
    (he : ∀ σ : V → Spin 2, ∀ x,
      Complex.cos z * ((σ x).val 0 : ℂ) + Complex.sin z * ((σ x).val 1 : ℂ) =
        ((σ x).val j : ℂ)) :
    ‖legValue (N := 2) 0 1 u v J (site V) (Sum.elim a b) (turn V) z‖ =
      jointZ u v J a b j := by
  suffices h : legValue (N := 2) 0 1 u v J (site V) (Sum.elim a b) (turn V) z =
      (jointZ u v J a b j : ℂ) by
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (jointZ_pos _ _ _ _ _ _)]
  rw [jointZ, LeeYang.partition, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [Complex.ofReal_exp]
  apply congrArg Complex.exp
  simp [legAction, act, LeeYang.projection, Fintype.sum_sum_type, turn, site, he, add_assoc]

theorem jointZ_le_of_pos (hJ : ∀ e, 0 ≤ J e) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 ≤ b x) :
    jointZ u v J a b 0 ≤ Real.exp (2 * cross u v J a b) * jointZ u v J a b 1 := by
  classical
  have hg (k : V ⊕ V) : 0 ≤ Sum.elim a b k := by
    cases k with
    | inl x => exact (ha x).le
    | inr x => exact hb x
  have hd (k : V ⊕ V) : turn V k = 0 ∨ turn V k = -1 := by
    cases k <;> simp [turn]
  have hs (x : V) : ∃ k, site V k = x ∧ 0 < Sum.elim a b k :=
    ⟨.inl x, rfl, ha x⟩
  have h := two_leg_bound (u := u) (v := v) hJ hg hd hs
  rw [curvature_pair, norm_pair (j := 0) (by simp), norm_pair (j := 1) (by simp)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
