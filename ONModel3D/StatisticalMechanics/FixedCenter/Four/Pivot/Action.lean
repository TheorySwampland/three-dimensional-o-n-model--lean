module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Penalty
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach

/-! On the unit shell the normalized density agrees exactly
with the pendant Gibbs law. A Gaussian observation contributes a likelihood
factor, retaining the density of the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

open LayerBridge.Capacity (exchange)
open Stiffness.Predict (action joined_one radius_one)

omit [DecidableEq T] in
theorem C_pos (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) : 0 < C β p a b s h :=
  div_pos (Real.exp_pos _)
    (LeeYang.partition_pos (Anisotropy.continuous_pendantAction β p a b s h))

omit [DecidableEq T] in
theorem g_pos (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (y : Vertex T → SpinSpace N) :
    0 < g β p a b s h y :=
  mul_pos (C_pos _ _ _ _ _ _) (Wick.weight_pos _ _)

omit [DecidableEq T] in
theorem f_pos (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (c : Fin N)
    (S : Finset T) (ξ : S → ℝ) (y : Vertex T → SpinSpace N) : 0 < f β p a b s h c S ξ y :=
  mul_pos (g_pos _ _ _ _ _ _ _) (Noise.phi_pos _ _ _)

theorem action_eq (β : ℝ) (p : Site →+ T) (a : Fin N) (h : ℝ) (σ : Vertex T → Spin N) :
    action (J β p) (u a h) (fun i => (σ i).val) =
      exchange source (sink p) (strength β) σ + h * ∑ x, (σ (.inr x)).val a := by
  rw [action, J_sum β p (fun i j => ⟪(σ i).val, (σ j).val⟫_ℝ)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0), exchange, Finset.sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [real_inner_comm (σ (sink p e)).val]
    ring
  · simp [Fintype.sum_sum_type, u, load, real_inner_smul_left, EuclideanSpace.inner_single_left,
      Finset.mul_sum]

theorem density_eq (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (σ : Vertex T → Spin N) :
    g β p a b s h (fun i => (σ i).val) *
      Real.exp (action (J β p) (u a h) (fun i => (σ i).val)) =
      Real.exp (pendantAction β p a b s h σ) / LeeYang.partition (pendantAction β p a b s h) := by
  rw [g, C, weight_eq, penalty_eq hab, action_eq, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← Real.exp_add, ← Real.exp_add, pendantAction]
  ring_nf

theorem mass_g (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (F : (Vertex T → SpinSpace N) → ℝ) :
    Wick.mass (J β p) (u a h) (fun y => g β p a b s h y * F y) 1 =
      ∫ σ, F (fun i => (σ i).val) ∂Record.law (pendantAction β p a b s h) := by
  rw [← Record.mean_eq_integral, LeeYang.mean, ← integral_div, Wick.mass,
    Stiffness.Predict.shell, radius_one, one_mul, Stiffness.Predict.total]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [joined_one]
  rw [mul_comm (g _ _ _ _ _ _ _), mul_assoc, density_eq β p hab, mul_div_assoc]

theorem mass_f (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
    (S : Finset T) (ξ : S → ℝ) (F : (Vertex T → SpinSpace N) → ℝ) :
    Wick.mass (J β p) (u a h) (fun y => f β p a b s h c S ξ y * F y) 1 =
      ∫ σ, Noise.phi S (fun k : T => (σ (.inr k)).val c) ξ * F (fun i => (σ i).val)
        ∂Record.law (pendantAction β p a b s h) := by
  simp only [f, mul_assoc]
  exact mass_g β p hab s h (fun y => Noise.phi S (fun k => y (.inr k) c) ξ * F y)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
