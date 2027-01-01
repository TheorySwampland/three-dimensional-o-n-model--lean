module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Perturb

/-! The same perturbation budget works for all conjugated
chains, including the reflection-balanced choice of right inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open scoped Topology Classical

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ C K r s δ e : ℝ}
    {G : System V X E Z C} {J : (X 0 → E) →L[ℝ] V 0}
    {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

namespace Perturb
variable (h : Perturb G J L ρ K s e) (k : Response.Margin C K r ρ s δ e)

include h k in
theorem window (z : Z) :
    Spatial G.chain J L ρ C δ (G.P z) (G.W z) := by
  refine ⟨h.control.weighted z,?_,?_⟩
  · let Q := G.W z 0
    let P := G.P z 0
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (conjugate Q P J) (conjugate Q P G.J) (conjugate Q P (G.chain.B 0))
    rw [difference,difference,difference] at ht
    exact ht.trans ((add_le_add le_rfl (h.control.error z)).trans
      ((h.source z).trans k.input))
  intro j
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) k.nonneg) ?_
  intro x
  obtain ⟨y,rfl⟩ := (G.P z j.castSucc).surjective x
  rw [intertwine]
  exact (h.spatial z j y).trans
    (mul_le_mul_of_nonneg_right (height k j) (norm_nonneg _))

theorem balance (g : G.Action) (h : Perturb G J L ρ K s e) :
    Perturb g.balanced J L ρ K s e :=
  ⟨g.balanced_control h.control,h.inlet,h.layer,h.source,h.spatial⟩

end Perturb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
