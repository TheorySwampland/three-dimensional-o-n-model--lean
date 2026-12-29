module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge

/-! Realization of a side action in the common Hilbert space.
A self-adjoint lift preserving the physical sector intertwines its
compression with the action on conditional functions. -/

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

variable {A : q.space →L[ℂ] q.space} {U : K →L[ℂ] K}
  (hu : U.adjoint = U) (hι : ∀ f, U (B.ι f) = B.ι (A f))
  (hp : ∀ x, U (B.p x) ∈ Set.range B.p)

include hu hι hp in
theorem read_lift (f : q.space) : B.p (B.read (A f)) = U (B.p (B.read f)) := by
  obtain ⟨y, hy⟩ := hp (B.read f)
  rw [← hy]
  apply congrArg B.p
  apply ext_inner_right ℂ
  intro x
  obtain ⟨z, hz⟩ := hp x
  rw [B.read_inner, ← hι, ← ContinuousLinearMap.adjoint_inner_right, hu, ← hz,
    ← B.read_inner, ← B.p.inner_map_map (B.read f) z, hz,
    ← ContinuousLinearMap.adjoint_inner_left, hu, ← hy, B.p.inner_map_map]

include hu hι hp in
theorem commute_of_lift (ha : A.adjoint = A) : Commute B.shadow A := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  change ⟪f, B.shadow (A g)⟫_ℂ = ⟪f, A (B.shadow g)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left A, ha, B.shadow_inner, B.shadow_inner,
    ← B.p.inner_map_map (B.read f), ← B.p.inner_map_map (B.read (A f)),
    B.read_lift hu hι hp, B.read_lift hu hι hp,
    ← ContinuousLinearMap.adjoint_inner_left, hu]

theorem commute_side {i : I} {s : Set (C × X)} {hs : MeasurableSet s}
    {W : K →L[ℂ] K} (hw : W.adjoint = W)
    (hwι : ∀ f, W (B.ι f) = B.ι (q.side i s hs f))
    (hwp : ∀ x, W (B.p x) ∈ Set.range B.p) :
    Commute B.shadow (q.side i s hs) :=
  B.commute_of_lift hw hwι hwp (cut_adjoint _ _ _)

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
