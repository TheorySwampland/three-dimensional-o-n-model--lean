module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Turns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection

/-! Restrict the coordinate half-turns to a stable magnetic level.
The centered trace projects to a fixed source on every such level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level

open Critical Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Thermal.Dose
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral (Turns)
open Thermal.Dose.Neutral.Dipole (base fixed)
open Thermal.Infrared
open scoped InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {E : Submodule ℝ (Magnetic K Δ)} {C : ProperCone ℝ E}

theorem turns (g : Geometry K Δ)
    (hE : ∀ i : Fin 3, ∀ y ∈ E, Leg.flip K Δ i y ∈ E)
    (hC : ∀ i : Fin 3, ∀ y : E, y ∈ C → (⟨Leg.flip K Δ i y.val,hE i _ y.property⟩ : E) ∈ C) :
    ∃ R : Turns C, ∀ i x, (R.move i x).val = Leg.flip K Δ i x.val := by
  let T (i : Fin 3) (x : E) : E := ⟨Leg.flip K Δ i x.val,hE i _ x.property⟩
  have hv (i : Fin 3) (x : E) : T i (T i x) = x := Subtype.ext (g.flip_twice i x.val)
  let L (i : Fin 3) : E ≃ₗᵢ[ℝ] E :=
    { toFun := T i
      invFun := T i
      left_inv := hv i
      right_inv := hv i
      map_add' := fun x y => Subtype.ext (map_add (Leg.flip K Δ i) x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul (Leg.flip K Δ i) a x.val)
      norm_map' := fun x => by
        change ‖Leg.flip K Δ i x.val‖ = ‖x.val‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,g.flip_inner] }
  have hc (x : E) : L 2 x = L 0 (L 1 x) :=
    Subtype.ext (g.flip_comp (by decide : (0:Fin 3) ≠ 1)
      (by decide : (0:Fin 3) ≠ 2) (by decide : (1:Fin 3) ≠ 2) x.val).symm
  exact ⟨⟨L,hv,hc,hC⟩,fun _ _ => rfl⟩

theorem turns_fixed [E.HasOrthogonalProjection] (g : Geometry K Δ)
    (hE : ∀ i : Fin 3, ∀ y ∈ E, Leg.flip K Δ i y ∈ E)
    (R : Turns C) (hR : ∀ i x, (R.move i x).val = Leg.flip K Δ i x.val) (i : Fin 3) :
    R.move i (E.orthogonalProjectionOnto (base K Δ)) = E.orthogonalProjectionOnto (base K Δ) := by
  have had (x y : Magnetic K Δ) : ⟪Leg.flip K Δ i x,y⟫_ℝ = ⟪x,Leg.flip K Δ i y⟫_ℝ := by
    rw [← g.flip_inner i x,g.flip_twice]
  apply Subtype.ext
  rw [hR,Submodule.coe_orthogonalProjectionOnto_apply,
    ← Energy.commute_projection _ _ had (hE i) (hE i),fixed g]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level
end
