module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two simultaneous sweeps form a strict contraction in the usual
supremum norm. This gives a bounded linear solution operator independent
of the number of layers, without changing the norms on the two bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary

open Function Filter
open scoped NNReal Topology

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {D : Chain 𝕜 V E} {ρ : 𝕜} {C : ℝ}

structure Stable (D : Chain 𝕜 V E) (ρ : 𝕜) (C : ℝ) : Prop extends Bounds D ρ C where
  margin : 4 * gain C ^ 2 * ‖ρ‖ ≤ 1/2

/-- The scale threshold depends only on the common operator bound. -/
theorem stable_near (C : ℝ) :
    ∀ᶠ ρ : 𝕜 in 𝓝 0, ∀ D : Chain 𝕜 V E, Bounds D ρ C → Stable D ρ C := by
  have ht : Tendsto (fun ρ : 𝕜 => 4 * gain C ^ 2 * ‖ρ‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : 𝕜)).const_mul (4 * gain C ^ 2)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with ρ h
  exact fun _ hd => ⟨hd, h⟩

def price (C : ℝ) := 2 * gain C * (2 * gain C + 1)

namespace Stable

variable (h : Stable D ρ C) (a : ∀ i, V i)

include h

theorem contract : ContractingWith (1/2 : ℝ≥0) ((D.step ρ a)^[2]) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [dist_eq_norm, iterate_succ_apply', iterate_zero_apply, Chain.step_sub]
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    (h.double (x-y)).trans (mul_le_mul_of_nonneg_right h.margin (norm_nonneg _))

theorem unique {x y : D.State} (hx : IsFixedPt (D.step ρ a) x)
    (hy : IsFixedPt (D.step ρ a) y) : x = y :=
  (h.contract a).fixedPoint_unique' (hx.iterate 2) (hy.iterate 2)

theorem bound {x : D.State} (hx : IsFixedPt (D.step ρ a) x) :
    ‖x‖ ≤ price C * ‖a‖ := by
  have hh := (h.contract a).dist_le_of_fixedPoint 0 (hx.iterate 2)
  rw [dist_zero_left, dist_zero_left, iterate_succ_apply', iterate_one] at hh
  norm_num at hh
  have h₀ := h.first a
  have h₁ := (h.step a (D.step ρ a 0)).trans (mul_le_mul_of_nonneg_left
    ((h.simple_cost a _).trans (add_le_add
      (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)) le_rfl)) h.gain_nonneg)
  unfold price
  linarith only [hh, h₁]

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

def point : D.State := (h.contract a).fixedPoint _

theorem fixed : IsFixedPt (D.step ρ a) (h.point a) :=
  (h.contract a).isFixedPt_fixedPoint_iterate

theorem point_add (b : ∀ i, V i) : h.point (a+b) = h.point a + h.point b := by
  apply h.unique _ (h.fixed _)
  exact ((D.update ρ).map_add (a, h.point a) (b, h.point b)).trans
    (congrArg₂ (· + ·) (h.fixed a).eq (h.fixed b).eq)

theorem point_smul (c : 𝕜) : h.point (c • a) = c • h.point a := by
  apply h.unique _ (h.fixed _)
  exact ((D.update ρ).map_smul c (a, h.point a)).trans
    (congrArg (c • ·) (h.fixed a).eq)

def solve : (∀ i, V i) →L[𝕜] D.State :=
  LinearMap.mkContinuous
    { toFun := fun a => h.point a
      map_add' := fun a b => h.point_add a b
      map_smul' := fun c a => h.point_smul a c }
    (price C) (fun a => h.bound a (h.fixed a))

theorem solve_fixed : D.step ρ a (h.solve a) = h.solve a := (h.fixed a).eq

theorem norm_solve : ‖h.solve‖ ≤ price C := by
  have hp : 0 ≤ price C := by
    have := h.gain_nonneg
    unfold price
    positivity
  exact h.solve.opNorm_le_bound hp (fun a => h.bound a (h.fixed a))

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
