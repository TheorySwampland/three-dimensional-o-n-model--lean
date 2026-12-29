module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Local

/-! Local compact windows are total in any fixed cyclic realization of the first vacuum leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom Submodule
open Projection
open scoped InnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {D : Set (Point 2)} {a : Point 2}

theorem sector_windows_dense (V : H →ₗᵢ[ℂ] E) (b : RealTest → H)
    (hleg : ∀ f : RealTest, HasCompactSupport ⇑f → V (b f) = leg J 0 f)
    (hdense : Dense (Submodule.span ℂ (windows b Set.univ) : Set H))
    (hr : J.IsRegular) (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W) (hD : D ∈ 𝓝 a) :
    Dense (Submodule.span ℂ (windows b D) : Set H) := by
  let L := Submodule.span ℂ (windows b D)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  have hzero (f : Fin 1 → RealTest) (hf : ∀ i, Inside D (f i)) :
      ⟪V x, (product J (fun _ => 0) f).val⟫_ℂ = 0 := by
    have hmem : b (f 0) ∈ L.topologicalClosure :=
      L.le_topologicalClosure (Submodule.subset_span ⟨f 0, hf 0, rfl⟩)
    have he := (mem_orthogonal' _ _).mp hx _ hmem
    rw [← V.inner_map_map x, hleg _ (hf 0).1] at he
    simpa only [product, JointField.word, List.ofFn_succ, List.ofFn_zero, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Projection.leg, Projection.field] using he
  have hz (f : RealTest) (hf : HasCompactSupport ⇑f) : ⟪x, b f⟫_ℂ = 0 := by
    rw [← V.inner_map_map, hleg f hf]
    have he := Reeh.word_zero hr had hw hW hD (fun _ : Fin 1 => 0) (V x) hzero
      (fun _ => JointField.complexify f)
    simpa only [JointField.wordVector, JointField.vector, JointField.word, List.ofFn_succ,
      List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Projection.leg, Projection.field] using he
  have hs : Submodule.span ℂ (windows b Set.univ) ≤ LinearMap.ker (innerSL ℂ x).toLinearMap :=
    Submodule.span_le.mpr (by
      rintro _ ⟨f,hf,rfl⟩
      exact LinearMap.mem_ker.mpr (hz f hf.1))
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact closure_minimal (fun _ hy => hs hy)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) (hdense x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
