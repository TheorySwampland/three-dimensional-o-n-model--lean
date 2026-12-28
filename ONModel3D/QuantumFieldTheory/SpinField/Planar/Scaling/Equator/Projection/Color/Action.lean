module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exterior
public import UniqueCFT.Field.Spectrum.Gram

/-!
# Component exchange on magnetic trial vectors

The Gram matrix determines the internal isometry on the actual joint
Hilbert space. It permutes the Hermitian trials with their supports
and coefficients unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color

open Critical Critical.Interaction Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {μ : FieldLaw 2} {B : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {D : Set (Point 2)}
    (ho : OrthogonalLaw μ) (hm : Reconstructs μ B W)
    (hr : J.IsRegular) (had : ∀ a, J.adjoint a = a) (hw : J.Represents W)

include ho hm hr had hw

omit [CompleteSpace E] in
theorem gram (e : Equiv.Perm (Fin 2)) :
    SameGram J.vector (J.vector ∘ permute e) := by
  intro u v
  simp only [Function.comp_apply]
  rw [← Reeh.pairing_vector hr had hw, ← Reeh.pairing_vector hr had hw]
  exact Color.inner ho e hm u v

theorem action (a : Fin 2) (D : Set (Point 2)) :
    ∃ R : E →ₗᵢ[ℂ] E, (∀ f, R (leg J 0 f) = leg J a f) ∧
      (∀ f, R (leg J a f) = leg J 0 f) ∧
      ∀ y ∈ Submodule.span ℝ (trials J D), R y ∈ Submodule.span ℝ (trials J D) := by
  let e := Equiv.swap (0 : Fin 2) a
  have hg := gram ho hm hr had hw e
  let R := hg.isometry hr.cyclic
  have he (u) : R (J.vector u) = J.vector (permute e u) := hg.isometry_apply hr.cyclic u
  have hl (i : Fin 2) (f : RealTest) : R (leg J i f) = leg J (e i) f := by
    have h := he [(i, JointField.complexify f)]
    simpa only [JointField.vector, JointField.word, permute, List.map_singleton,
      List.prod_singleton, leg, field] using h
  refine ⟨R, fun f => by simpa only [e, Equiv.swap_apply_left] using hl 0 f,
    fun f => by simpa only [e, Equiv.swap_apply_right] using hl a f, ?_⟩
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, c, rfl⟩ := hy
    have hs : JointField.IsLocalWord D (permute e u) := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      exact hu p hp
    have ht : J.starWord (permute e u) = permute e (J.starWord u) := by
      simp only [JointField.starWord, permute, ← List.map_reverse, List.map_map]
      simp only [Function.comp_def, had]
    rw [map_add, map_smul, map_smul, he, he, ← ht]
    exact Submodule.subset_span (show _ ∈ trials J D from ⟨_, hs, c, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c _ _ ha =>
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    exact Submodule.smul_mem _ c ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color
end
