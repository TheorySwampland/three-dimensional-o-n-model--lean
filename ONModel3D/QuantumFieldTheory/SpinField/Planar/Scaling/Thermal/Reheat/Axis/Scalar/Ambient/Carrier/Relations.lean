module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Extension

/-! Identities of ordered words extend to their closed magnetic span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier

open Filter Set
open scoped Topology InnerProductSpace

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : ι → E} {Y : ι → H}

/-- Extend a relation between linear operators from finite words. -/
theorem on_sector {A B : E →L[ℂ] H} (h : ∀ i, A (X i) = B (X i)) {x : E}
    (hx : x ∈ sector X) : A x = B x := by
  obtain ⟨c,hc⟩ := approximate hx
  refine tendsto_nhds_unique (((A.continuous.tendsto x).comp hc).congr ?_)
    ((B.continuous.tendsto x).comp hc)
  intro n
  simp only [Function.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,h]

/-- A joint identity on the available words holds on both closed spans. -/
theorem pair {A B : E →L[ℂ] H} {C D : E →L[ℂ] E}
    (h : ∀ i j, ⟪A (X i),B (X j)⟫_ℂ = ⟪C (X i),D (X j)⟫_ℂ)
    {x y : E} (hx : x ∈ sector X) (hy : y ∈ sector X) :
    ⟪A x,B y⟫_ℂ = ⟪C x,D y⟫_ℂ := by
  obtain ⟨a,ha⟩ := approximate hx
  obtain ⟨b,hb⟩ := approximate hy
  have h₁ := ((A.continuous.tendsto x).comp ha).inner (𝕜 := ℂ) ((B.continuous.tendsto y).comp hb)
  have h₂ := ((C.continuous.tendsto x).comp ha).inner (𝕜 := ℂ) ((D.continuous.tendsto y).comp hb)
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (.of_forall fun n => ?_)
  simp only [Function.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,h]

theorem takes {κ : Type*} {Z : κ → H} {J : E →L[ℂ] H} (h : ∀ i, J (X i) ∈ sector Z)
    {x : E} (hx : x ∈ sector X) : J x ∈ sector Z := by
  have he : sector X ≤ (sector Z).comap J.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage J.continuous)
    rintro _ ⟨i,rfl⟩
    exact h i
  exact he hx

theorem reflected {U : E →ₗᵢ[ℂ] E} {J : E →L[ℂ] H}
    (h : ∀ i j, ⟪Y i,Y j⟫_ℂ = ⟪U (X i),X j⟫_ℂ)
    (hJ : ∀ i, J (X i) = Y i) {x y : E} (hx : x ∈ sector X) (hy : y ∈ sector X) :
    ⟪J x,J y⟫_ℂ = ⟪U x,y⟫_ℂ :=
  pair (A := J) (B := J) (C := U.toContinuousLinearMap) (D := ContinuousLinearMap.id ℂ E)
    (fun i j => by rw [hJ,hJ,h i j]; rfl) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
