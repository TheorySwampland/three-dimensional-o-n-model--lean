module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Assembly

/-! Reconstruct the neutral half-turns from their action on
projected readings. No prior group action on the physical
level is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Leg (Magnetic Geometry)
open Selection.Threshold (Fiber)
open Mirror (singlet)
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {P : Fiber.{0,0}} {Ω : P.E}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {Q : FieldLaw 2} {μ : Spectrum}

theorem turns_of_image [FiniteDimensional ℝ E] (h : Geometry K Δ) (J : E →ₗᵢ[ℝ] Magnetic K Δ)
    (ht : Submodule.span ℝ S = ⊤)
    (hs : ∀ i : Fin 3, ∀ x ∈ S, ∃ y ∈ S, J y = Leg.flip K Δ i (J x)) :
    ∃ R : Turns (generated S), ∀ i x, J (R.move i x) = Leg.flip K Δ i (J x) := by
  have ha (i : Fin 3) (x : E) : ∃ y : E, J y = Leg.flip K Δ i (J x) := by
    let L := (Leg.flip K Δ i).toLinearMap.comp J.toLinearMap
    have hh : Submodule.span ℝ S ≤ (LinearMap.range J.toLinearMap).comap L := by
      refine Submodule.span_le.mpr fun y hy => ?_
      obtain ⟨z,_,hz⟩ := hs i y hy
      exact ⟨z,hz⟩
    exact hh (show x ∈ Submodule.span ℝ S by rw [ht]; trivial)
  choose T he using ha
  have hv (i : Fin 3) (x : E) : T i (T i x) = x := by
    apply J.injective
    rw [he,he,h.flip_twice]
  let L (i : Fin 3) : E ≃ₗᵢ[ℝ] E :=
    { toFun := T i
      invFun := T i
      left_inv := hv i
      right_inv := hv i
      map_add' := fun x y => by
        apply J.injective
        rw [he,map_add,map_add,map_add,he,he]
      map_smul' := fun a x => by
        change T i (a • x) = a • T i x
        apply J.injective
        rw [he,map_smul,map_smul,map_smul,he]
      norm_map' := fun x => by
        change ‖T i x‖ = ‖x‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← J.norm_map (T i x),← J.norm_map x,he,← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq,h.flip_inner] }
  have hc (x : E) : L 2 x = L 0 (L 1 x) := by
    change T 2 x = T 0 (T 1 x)
    apply J.injective
    rw [he,he,he,h.flip_comp (by decide : (0:Fin 3) ≠ 1)
      (by decide : (0:Fin 3) ≠ 2) (by decide : (1:Fin 3) ≠ 2)]
  have hm (i : Fin 3) (x : E) (hx : x ∈ S) : L i x ∈ S := by
    obtain ⟨y,hy,hh⟩ := hs i x hx
    have hl : L i x = y := J.injective ((he i x).trans hh.symm)
    rwa [hl]
  exact ⟨rotations L hv hc hm,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
