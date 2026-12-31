module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restoring the input amplitude and level normalization turns
the uniform bounds into the estimates needed for the first variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Reference.Boundary
open Response (Normalized)
open Locality (conjugate reweight)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

variable {N : ℕ} {u ε A K : ℝ} {W : ℕ → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {y : ∀ i, V i} {z : ∀ i, W i} {T : ∀ i, W i →L[ℝ] W (i+1)}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : F →L[ℝ] W 0}

namespace Sector

variable (S : Sector L J U T u) (c : Controller D J L ρ C δ) {R : ℝ}

theorem input_bound (hu : 0 ≤ u) (hy : ‖y‖ ≤ K)
    (hp : 0 ≤ Response.price C δ) (hr : Response.price C δ * K ≤ R*ε) (N : ℕ) :
    ‖S.includeInput (u^N • c.b y)‖ ≤ R * size ε u N 0 := by
  refine (Cauchy.apply_le S.includeInput S.budget _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hu _)]
  refine (mul_le_mul_of_nonneg_left (((c.b.le_of_opNorm_le c.bound y).trans
    (mul_le_mul_of_nonneg_left hy hp)).trans hr) (pow_nonneg hu N)).trans_eq ?_
  unfold size
  rw [Nat.sub_zero]
  ring

theorem tangent_bound (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (hy : ‖y‖ ≤ K)
    (hp : 0 ≤ Response.price C δ) (ha : Response.price C δ * K ≤ A*ε)
    (hz : ∀ i ≤ m, S.extend N y i = z i) (i : ℕ) (hi : i ≤ m) :
    ‖S.extend N (y+c.w y) i - z i‖ ≤ A * size ε u N i * ρ^i := by
  let j : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  rw [← hz i hi]
  change ‖S.extend N (y+c.w y) j.val - S.extend N y j.val‖ ≤ _
  rw [S.at_level,S.at_level,Pi.add_apply,map_add,smul_add,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hu _)]
  have hw := c.cost y j
  rw [Real.norm_eq_abs,abs_of_nonneg hρ] at hw
  refine (mul_le_mul_of_nonneg_left ((Cauchy.apply_le _ (S.norm j) _).trans
    (hw.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hy hp).trans ha)
      (pow_nonneg hρ _)))) (pow_nonneg hu _)).trans_eq ?_
  change u^(N-i) * (ρ^i * (A*ε)) = _
  unfold size
  ring

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
