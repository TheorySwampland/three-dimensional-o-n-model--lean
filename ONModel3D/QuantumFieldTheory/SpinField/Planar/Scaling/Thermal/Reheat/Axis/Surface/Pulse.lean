module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Pulse

/-! Move the axial trace to the physical Hilbert space, preserving
the closed span of its positive-depth packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Critical Set Scalar
open Equator.Rigid.Special.Axis.MagneticNet (LocalEmbedding)
open UniqueCFT.Modular.Inclusion (Ground)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H}
    {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D : ℝ} {b : Bounds B F D}

def tracePulse (h : LocalEmbedding N G J) (P : TracePulse N b) : TracePulse G b where
  point := J ∘ P.point
  gram z w := (J.inner_map_map _ _).trans (P.gram z w)
  wave := P.wave
  analytic := P.analytic
  euclidean := P.euclidean
  turns := P.turns
  pulse := by
    intro O ho f hf hc hs
    obtain ⟨x,hx,hm,hr⟩ := P.pulse O ho f hf hc hs
    refine ⟨J x,network_map h ho hx,?_,fun z => (J.inner_map_map _ _).trans (hr z)⟩
    let L := Submodule.span ℂ (range (J ∘ P.point))
    have hi : (Submodule.span ℂ (range P.point)).topologicalClosure ≤
        L.topologicalClosure.comap J.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (L.isClosed_topologicalClosure.preimage J.continuous)
      rintro _ ⟨z,rfl⟩
      exact L.le_topologicalClosure (Submodule.subset_span ⟨z,rfl⟩)
    exact hi hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
