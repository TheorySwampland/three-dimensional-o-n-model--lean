module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Spatial
import Mathlib.Tactic.FinCases

/-! Exchanging the two spatial axes conjugates genuine row translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Lower.Symmetry (Flip)

open Cone (spatial spatial_ae)

variable (β : Band)

local notation "J" => unitary Flip.swap β

def flip (P : Whole β →L[ℂ] Whole β) : Whole β →L[ℂ] Whole β :=
  (↑J : Whole β →L[ℂ] Whole β) * P * (↑J : Whole β →L[ℂ] Whole β)

theorem flip_apply (P : Whole β →L[ℂ] Whole β) (x : Whole β) :
    flip β P x = J (P (J x)) := rfl

theorem flip_apply_unitary (P : Whole β →L[ℂ] Whole β) (x : Whole β) :
    flip β P (J x) = J (P x) := by
  rw [flip_apply,twice]

theorem flip_mul (P Q : Whole β →L[ℂ] Whole β) :
    flip β (P*Q) = flip β P * flip β Q := by
  ext x : 1
  simp only [flip_apply,mul_apply_eq_comp,twice]

private theorem swap_add (v w : Site) :
    Flip.swap.lattice (v+w) =
      Flip.swap.lattice v + Flip.swap.lattice w := by
  funext j
  fin_cases j <;> rfl

private theorem spatial_covariant (v : Site) (hv : v 0 = 0) (x : Whole β) :
    J (spatial β v hv x) =
      spatial β (Flip.swap.lattice v) ((Flip.swap.lattice_time v).trans hv) (J x) := by
  let e := Flip.swap.lattice
  have hflip := preserving Flip.swap β
  have hshift := shift_preserves β (e v)
  apply Subtype.ext
  apply Lp.ext
  calc
    _ =ᵐ[(XY.freeState β).toMeasure] fun σ => x.val (shift v (σ ∘ e)) :=
      (unitary_ae Flip.swap β _).trans
        (hflip.quasiMeasurePreserving.ae_eq_comp (spatial_ae β v hv x))
    _ =ᵐ[(XY.freeState β).toMeasure] fun σ => x.val (shift (e v) σ ∘ e) :=
      .of_forall fun σ => congrArg x.val (funext fun j => congrArg σ (swap_add v j))
    _ =ᵐ[(XY.freeState β).toMeasure] _ :=
      ((spatial_ae β (e v) _ (J x)).trans
        (hshift.quasiMeasurePreserving.ae_eq_comp (unitary_ae Flip.swap β x))).symm

theorem spatial_flip (v : Site) (hv : v 0 = 0) :
    flip β (spatial β v hv) =
      spatial β (Flip.swap.lattice v) ((Flip.swap.lattice_time v).trans hv) := by
  ext x : 1
  rw [flip_apply,spatial_covariant,twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry
end
