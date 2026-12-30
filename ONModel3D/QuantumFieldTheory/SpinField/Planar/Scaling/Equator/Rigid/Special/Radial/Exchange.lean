module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Heated

/-! Commutation of a field with a bounded operator from the comparison of the
two orders at positive heat. One heat factor stays on each side, and only
the factor between the field and the operator is removed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H} {Y : H →L[ℂ] H}

namespace Heated

variable (Φ : Heated U heat J) (hc : Clock U heat)
include hc

omit [CompleteSpace H] in
private theorem heat_zero {x : H} (h : ∀ a, 0 < a → heat a x = 0) : x = 0 := by
  refine tendsto_nhds_unique (hc.strong x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (h a ha).symm

/-- Heat on the left of the field. -/
theorem heat_field (h : J) {a : ℝ} (ha : 0 < a) (v : orbit U) :
    Tendsto (fun s => Φ.op h (a + s) s v) (𝓝[>] 0) (𝓝 (heat a (Φ.field hc h v))) := by
  refine (((heat a).continuous.tendsto _).comp (Φ.field_tendsto hc h v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact DFunLike.congr_fun (Φ.left h hs hs ha.le) v.val

private theorem heated_vector (h : J) {c : ℝ} (hc' : 0 < c) (v : H) :
    Tendsto (fun s => Φ.op h s (s + c) v) (𝓝[>] 0)
      (𝓝 (Φ.field hc h ⟨heat c v,hc.regular c hc' v⟩)) := by
  refine (Φ.field_tendsto hc h ⟨heat c v,hc.regular c hc' v⟩).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hr := DFunLike.congr_fun (Φ.right h hs hs hc'.le) v
  rw [add_comm s c]
  exact hr

/-- Compare the two orders of a field and a bounded operator with a small
heat factor between them. The adjoint operator commutes with the field. -/
theorem exchange (h : J) (hreal : ∀ a, 0 < a → ∀ v w, ⟪v,Φ.op h a a w⟫_ℂ = ⟪Φ.op h a a v,w⟫_ℂ)
    (hY : ∀ v ∈ orbit U, Y v ∈ orbit U) (hY' : ∀ v ∈ orbit U, Y.adjoint v ∈ orbit U)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hs : ∀ a c, 0 < a → 0 < c → ∀ v, Tendsto
      (fun s => Φ.op h (a + s) s (Y (heat c v)) - heat a (Y (Φ.op h s (s + c) v))) (𝓝[>] 0) (𝓝 0))
    (u : orbit U) : Φ.field hc h ⟨Y.adjoint u,hY' _ u.property⟩ = Y.adjoint (Φ.field hc h u) := by
  have h₀ (c : ℝ) (hc' : 0 < c) (v : H) :
      Φ.field hc h ⟨Y (heat c v),hY _ (hc.regular c hc' v)⟩ =
        Y (Φ.field hc h ⟨heat c v,hc.regular c hc' v⟩) := by
    refine sub_eq_zero.mp (heat_zero hc fun a ha => ?_)
    rw [map_sub]
    have h₁ := Φ.heat_field hc h ha ⟨Y (heat c v),hY _ (hc.regular c hc' v)⟩
    have h₂ := (((heat a ∘L Y).continuous.tendsto _).comp (Φ.heated_vector hc h hc' v))
    exact tendsto_nhds_unique (h₁.sub h₂) (hs a c ha hc' v)
  refine sub_eq_zero.mp (heat_zero hc fun c hc' => ?_)
  refine ext_inner_right ℂ fun v => ?_
  rw [hsym c hc',inner_zero_left,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
    ← Φ.field_symmetric hc h hreal ⟨Y.adjoint u,hY' _ u.property⟩ ⟨heat c v,hc.regular c hc' v⟩,
    ContinuousLinearMap.adjoint_inner_left]
  change ⟪u.val,Y (Φ.field hc h ⟨heat c v,hc.regular c hc' v⟩)⟫_ℂ -
    ⟪Φ.field hc h u,Y (heat c v)⟫_ℂ = 0
  rw [← h₀ c hc' v,Φ.field_symmetric hc h hreal u ⟨Y (heat c v),hY _ (hc.regular c hc' v)⟩,sub_self]

end Heated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
