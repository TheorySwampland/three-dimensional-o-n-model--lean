module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Pin
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Model
import Mathlib.Tactic

/-! The couplings of a graph as a symmetric matrix, and the vacuum at the squared radii `q`
as the one at the radii `√q`, with the product of the radii as the Jacobian,
plateau/hit.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open Graph.Bridge
open QuantumFieldTheory.SpinField.NonGaussian
open XY
open QuantumFieldTheory.SpinField.Critical.Charge (Transverse)
open LayerBridge.Capacity (exchange)
open Stiffness.Predict (action joined radius)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {q : I → ℝ}

/-- The matrix of the couplings of a graph. Both ends of a bond count. -/
def couple (u v : E → I) (J : E → ℝ) (x y : I) : ℝ :=
  ∑ e, ((if u e = x ∧ v e = y then J e else 0) + if u e = y ∧ v e = x then J e else 0)

omit [Fintype I] in
theorem couple_symm (x y : I) : couple u v J x y = couple u v J y x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

omit [Fintype I] in
theorem couple_nonneg (hJ : ∀ e, 0 ≤ J e) (x y : I) : 0 ≤ couple u v J x y :=
  Finset.sum_nonneg fun e _ => add_nonneg (ite_nonneg (hJ e) le_rfl) (ite_nonneg (hJ e) le_rfl)

omit [Fintype I] in
/-- The rate of a jump is half the coupling. -/
theorem couple_jump (hJ : ∀ e, 0 ≤ J e) (x y : I) :
    couple u v J x y = 2 * (graph u v J hJ).jump x y := by
  rw [Bridge.Graph.jump, Fintype.sum_prod_type, couple, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [Bridge.Graph.tail, Bridge.Graph.head, graph, Current.rate, ite_true, Bool.false_eq_true,
    ite_false]
  simp only [and_comm (a := v e = x)]
  split_ifs <;> ring

theorem action_couple (y : I → SpinSpace N) :
    action (couple u v J) 0 y = ∑ e, J e * ⟪y (u e), y (v e)⟫_ℝ := by
  have h1 : ∑ x, ∑ z, couple u v J x z * ⟪y x, y z⟫_ℝ = ∑ e, 2 * (J e * ⟪y (u e), y (v e)⟫_ℝ) := by
    simp only [couple, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset E))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [add_mul, Finset.sum_add_distrib, ite_and, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
    rw [real_inner_comm (y (u e)) (y (v e))]
    ring
  rw [action, h1, ← Finset.mul_sum]
  simp

/-- The product of the radii. -/
def product (q : I → ℝ) : ℝ := ∏ x, √(q x)

omit [DecidableEq I] in
theorem product_pos (hq : ∀ x, 0 < q x) : 0 < product q :=
  Finset.prod_pos fun x _ => Real.sqrt_pos.mpr (hq x)

omit [DecidableEq I] in
theorem det_dilate (h : i ≠ j) (q : I → ℝ) :
    LinearMap.det (Duration.Cut.dilate i j q) = product q ^ (N.val - 2) := by
  have h1 : Duration.Cut.dilate i j q = LinearMap.pi fun x =>
      (√(q x) • (LinearMap.id : Transverse i j →ₗ[ℝ] Transverse i j)).comp (LinearMap.proj x) := rfl
  have h2 : Module.finrank ℝ (Transverse i j) = N.val - 2 := by
    rw [finrank_euclideanSpace]
    have := Graph.Bridge.card_residual h
    omega
  rw [h1, LinearMap.det_pi, product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, h2, mul_one]

/-- The vacuum in both variables. -/
theorem vacuum_vacancy (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) :
    ENNReal.ofReal (Stiffness.Predict.vacuum (N := N) (couple u v J) 0 fun x => √(q x)) =
      Duration.Cut.scale i j ^ Fintype.card I * ENNReal.ofReal (product q) *
        vacancy (graph u v J hJ) i j q := by
  have hp := product_pos hq
  have hN : 2 ≤ N.val := by
    have := Graph.Bridge.card_residual h
    omega
  have h1 : radius N (fun x => √(q x)) = product q ^ (N.val - 1) := by
    rw [radius, product, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun x _ => by
      rw [Stiffness.Predict.radial, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : Stiffness.Predict.total (N := N) (couple u v J) 0 (fun _ => 1) (fun x => √(q x)) =
      LeeYang.partition (N := N) (exchange u v (dim u v J q)) := by
    rw [Stiffness.Predict.total, LeeYang.partition]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [one_mul, action_couple, exchange]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [joined, abs_of_nonneg (Real.sqrt_nonneg _), real_inner_smul_left,
      real_inner_smul_right, dim]
    ring
  have h3 := moment_vacancy (N := N) h hJ hq (u := u) (v := v)
  have h4 : ENNReal.ofReal (product q ^ (N.val - 1)) * ENNReal.ofReal |(product q ^ (N.val - 2))⁻¹| =
      ENNReal.ofReal (product q) := by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity)]
    congr 1
    have h5 : N.val - 1 = N.val - 2 + 1 := by omega
    rw [h5, pow_succ]
    field_simp
  rw [Stiffness.Predict.vacuum, Stiffness.Predict.shell, h1, h2,
    ENNReal.ofReal_mul (by positivity), ← h3, factor, det_dilate h, ← h4]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
