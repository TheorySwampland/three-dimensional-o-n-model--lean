module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Energy
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A reading that kills every fast-decaying finite combination
is represented by a single vector in the low radial band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

private theorem represent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (u : Word → E) (L : Word → ℝ)
    (h : ∀ X : Raw, lin u X ∈ Vᗮ → lin L X = 0) :
    ∃ v ∈ V, ∀ a, L a = ⟪v,u a⟫_ℝ := by
  let P := V.orthogonalProjectionOnto.toLinearMap.comp (lin u)
  have hk : LinearMap.ker P ≤ LinearMap.ker (lin L) := by
    intro X hX
    have hz : V.orthogonalProjectionOnto (lin u X) = 0 := LinearMap.mem_ker.mp hX
    exact LinearMap.mem_ker.mpr (h X (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz))
  let g : LinearMap.range P →ₗ[ℝ] ℝ :=
    ((LinearMap.ker P).liftQ (lin L) hk).comp P.quotKerEquivRange.symm.toLinearMap
  let φ : StrongDual ℝ (LinearMap.range P) := g.toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℝ (LinearMap.range P)).symm φ
  refine ⟨v.val.val,v.val.property,fun a => ?_⟩
  have hx (X : Raw) : lin L X = ⟪v.val.val,lin u X⟫_ℝ := by
    let y : LinearMap.range P := ⟨P X,LinearMap.mem_range_self P X⟩
    have he : ⟪v,y⟫_ℝ = φ y := InnerProductSpace.toDual_symm_apply
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v.val]
    change lin L X = ⟪v,y⟫_ℝ
    rw [he]
    change _ = (LinearMap.ker P).liftQ (lin L) hk
      (P.quotKerEquivRange.symm ⟨P X,LinearMap.mem_range_self P X⟩)
    rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.liftQ_apply]
  simpa only [lin_raw] using hx (raw a)

theorem band (r : Bond.Radial Q Δ μ) (g : Geometry r.K Δ) (hw : WordBound Q) (hd : 0 ≤ d)
    (hf : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ d))
    (L : Word → ℝ)
    (hl : ∀ {ι : Type} [Fintype ι], ∀ (w : ι → Word) (c : ι → ℝ),
      (∃ C : ℝ, ∀ h : ℝ, 2 ≤ h → h^d * |reflect r.K w c h| ≤ C) → ∑ i, c i * L (w i) = 0) :
    ∃ v ∈ Band (magneticExtension r.K) Δ d,
      ∀ a, L a = ⟪v,vector (magneticExtension r.K) Δ a⟫_ℝ := by
  refine represent _ _ _ fun X hx => ?_
  rw [lin_combine] at hx ⊢
  exact hl _ _ (reflect_decay r g hw hd hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
