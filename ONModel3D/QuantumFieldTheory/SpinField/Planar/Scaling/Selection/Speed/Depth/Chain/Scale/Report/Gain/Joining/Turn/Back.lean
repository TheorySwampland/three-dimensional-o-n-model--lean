module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Flat

/-! Recover invariance of a chosen right inverse on the finite-dimensional constant arrays. No equivariance on arbitrary nonconstant arrays is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Acceleration.Bundle (Sheet flat get)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (fixed)
open Critical

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem inverse_sector (T R : U →L[ℝ] U) (h : ∀ x, T (R x) = x)
    (C D : Submodule ℝ U) [FiniteDimensional ℝ C] (hd : D ≤ C)
    (hc : ∀ x ∈ C, T x ∈ C) (hr : ∀ x ∈ C, R x ∈ C)
    (ht : ∀ x ∈ D, T x ∈ D) : ∀ x ∈ D, R x ∈ D := by
  let A : C →ₗ[ℝ] C := T.toLinearMap.restrict hc
  have hi : Function.Injective A := by
    apply LinearMap.injective_iff_surjective.mpr
    exact fun y => ⟨⟨R y,hr _ y.property⟩,Subtype.ext (h _)⟩
  have hi' (x y : C) (he : T x.val = T y.val) : x = y := hi (Subtype.ext he)
  let B : D →ₗ[ℝ] D := T.toLinearMap.restrict ht
  let _ := FiniteDimensional.of_injective (Submodule.inclusion hd)
    (Submodule.inclusion_injective hd)
  have hb : Function.Injective B := by
    intro x y he
    have he' := hi' (Submodule.inclusion hd x) (Submodule.inclusion hd y)
      (congrArg Subtype.val he)
    exact Submodule.inclusion_injective hd he'
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hb ⟨x,hx⟩
  have he : R x = y.val := congrArg Subtype.val (hi'
    ⟨R x,hr _ (hd hx)⟩ (Submodule.inclusion hd y)
    ((h x).trans (congrArg Subtype.val hy).symm))
  rw [he]
  exact y.property

variable {Q : FieldLaw 2} {Δ p : ℝ} (sp : Spectrum Q Δ)
    [FiniteDimensional ℝ (low Q Δ p)]
    {d : Acceleration.Data E (Sheet Site (low Q Δ p))}
    {P P₀ : AddSubgroup E}
    (hs : Sustains d P₀ (flat Site (low Q Δ p)))
local notation "D" => Submodule.toAddSubgroup (inputs sp p)

include hs in
theorem sustain (hQ : ∀ j, ∀ x ∈ P, d.Q j x ∈ D)
    (hS : ∀ j, ∀ x ∈ D, d.S j x ∈ P) (hA : ∀ j, ∀ x ∈ D, d.A j (d.S j x) ∈ P)
    (hJ : ∀ x ∈ D, d.J x ∈ P) : Sustains d P D := by
  refine ⟨hQ,hS,hA,fun j => ?_,hJ⟩
  let _ := constants_finite (low Q Δ p)
  exact inverse_sector ((d.Q (j+1)).comp ((d.A j).comp (d.S j))) (d.R j)
    (d.right j) _ _ (inputs_le sp p)
    (fun x hx => hs.read _ _ (hs.forward j x hx)) (hs.back j)
    (fun x hx => hQ _ _ (hA j x hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
