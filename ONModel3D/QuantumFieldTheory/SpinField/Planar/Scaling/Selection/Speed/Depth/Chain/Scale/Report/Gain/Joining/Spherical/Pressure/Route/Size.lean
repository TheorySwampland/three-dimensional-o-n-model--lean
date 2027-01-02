module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Weight

/-! A common norm bound for the source and each spatially weighted cut.
For the short sheet the normalization still uses the full length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open scoped Topology Classical

variable {N n m : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {g : Observation.Grid n I}
    {Q : FieldLaw 2} {h : Micro F w g Q}
    {X : Fin (m+1) → Type} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K s δ e d α ε : ℝ} {G : System V X E Z C}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

open Letter.Packet.Field.Plane (mirrorTest)

variable {t : Reflection h}

namespace Lift

variable (q : Lift h G J (-1) α) (y : Field h t) {f : SpinTest 2}

theorem total (hα : 0 < α) (hK : 0 ≤ K)
    (hy : ∀ i ≤ N, ‖y.flow i f‖ ≤ K * α^(N-i)) : ‖q.normalized y f‖ ≤ K := by
  refine (pi_norm_le_iff_of_nonneg hK).mpr fun i => ?_
  rw [← q.isometry i,q.normalized_apply,norm_smul,norm_inv,norm_pow,
    Real.norm_of_nonneg hα.le,inv_mul_le_iff₀ (pow_pos hα _),mul_comm]
  exact hy _ ((Nat.le_of_lt_succ i.isLt).trans q.length)

variable {A : Z → F ≃L[ℝ] F} {T : Z → ∀ i, W i ≃L[ℝ] W i}
    (p : q.Weights A T)

include p in
theorem localize (hα : 0 < α) (hK : 0 ≤ K) (z : Z)
    (hy : ∀ i : Fin (m+1), ‖T z i.val (y.flow i.val f)‖ ≤ K * α^(N-i.val)) :
    ‖fun i => G.P z i (q.normalized y f i)‖ ≤ K := by
  refine (pi_norm_le_iff_of_nonneg hK).mpr fun i => ?_
  rw [← q.isometry i,p.state,q.normalized_apply,map_smul,norm_smul,norm_inv,norm_pow,
    Real.norm_of_nonneg hα.le,inv_mul_le_iff₀ (pow_pos hα _),mul_comm]
  exact hy i

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
