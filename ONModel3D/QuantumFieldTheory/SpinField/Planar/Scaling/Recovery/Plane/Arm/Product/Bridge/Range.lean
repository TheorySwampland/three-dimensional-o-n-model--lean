module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge

/-! Once the conditional functions are physical, approximation by products with
microscopic exterior functions rules out any further physical summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {q : Chart I C X}

namespace Bridge

variable (B : Bridge q H K)

/-- The physical function represented by a conditional coordinate. -/
def embedding (he : ∀ f, B.p (B.read f) = B.ι f) : q.space →ₗᵢ[ℂ] H where
  toLinearMap := B.read.toLinearMap
  norm_map' x := by
    change ‖B.read x‖ = ‖x‖
    rw [← B.p.norm_map, he, B.ι.norm_map]

theorem onto {Z : Set (K →L[ℂ] K)} (h : B.Source Z)
    (he : ∀ f, B.p (B.read f) = B.ι f) : Function.Surjective (B.embedding he) := by
  let T := B.p.toContinuousLinearMap.adjoint
  let V := (B.embedding he).toLinearMap.range.comap T.toLinearMap
  have hc : IsClosed (V : Set K) :=
    (B.embedding he).isometry.isClosedEmbedding.isClosed_range.preimage T.continuous
  have hs : (Submodule.span ℂ (B.products Z)).topologicalClosure ≤ V := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨w, hw, f, rfl⟩
    obtain ⟨g, hg⟩ := h.exterior w hw f ⟨B.read f, he f⟩
    refine ⟨g, ?_⟩
    change B.read g = B.p.toContinuousLinearMap.adjoint (w (B.ι f))
    apply ext_inner_right ℂ
    intro x
    rw [B.read_inner, ContinuousLinearMap.adjoint_inner_left]
    exact (hg x).symm
  intro x
  have hm : T (B.p x) ∈ Set.range (B.embedding he) := hs (h.span ⟨x, rfl⟩)
  rwa [show T (B.p x) = x from B.read_physical x] at hm

def identify {Z : Set (K →L[ℂ] K)} (h : B.Source Z) (he : ∀ f, B.p (B.read f) = B.ι f) :
    q.space ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (B.embedding he) (B.onto h he)

theorem physical_identify {Z : Set (K →L[ℂ] K)} (h : B.Source Z)
    (he : ∀ f, B.p (B.read f) = B.ι f) (f : q.space) :
    B.p (B.identify h he f) = B.ι f :=
  he f

theorem range_eq {Z : Set (K →L[ℂ] K)} (h : B.Source Z)
    (he : ∀ f, B.p (B.read f) = B.ι f) : Set.range B.p = Set.range B.ι := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := (B.identify h he).surjective y
    exact ⟨f, (B.physical_identify h he f).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨B.read f, he f⟩

theorem support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z : Set (K →L[ℂ] K)} (h : B.Source Z) (he : ∀ f, B.p (B.read f) = B.ι f)
    (j : E →ₗᵢ[ℂ] H)
    (hm : ∀ f, B.ι f ∈ Set.range (B.p.comp j) ↔ ∀ᵐ z ∂q.law, z ∉ q.event → f z = 0)
    (f : q.space) :
    B.identify h he f ∈ Set.range j ↔ ∀ᵐ z ∂q.law, z ∉ q.event → f z = 0 := by
  rw [← hm, ← B.physical_identify h he]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg B.p hx⟩, fun ⟨x, hx⟩ => ⟨x, B.p.injective hx⟩⟩

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
