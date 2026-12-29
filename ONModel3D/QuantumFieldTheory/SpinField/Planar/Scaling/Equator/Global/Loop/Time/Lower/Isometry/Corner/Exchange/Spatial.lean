module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial
import Mathlib.Tactic.FinCases

/-! Exchange the two spatial axes of a plane-record operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Light.Plane (Whole)
open Recovery.Plane.Cone (spatial spatial_ae)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

local notation "J" => Symmetry.Flip.swap.unitary hν

def flip (P : Whole ν →L[ℂ] Whole ν) : Whole ν →L[ℂ] Whole ν :=
  (↑J : Whole ν →L[ℂ] Whole ν) * P * (↑J : Whole ν →L[ℂ] Whole ν)

theorem flip_apply (P : Whole ν →L[ℂ] Whole ν) (x : Whole ν) :
    flip hν P x = J (P (J x)) := rfl

theorem flip_apply_unitary (P : Whole ν →L[ℂ] Whole ν) (x : Whole ν) :
    flip hν P (J x) = J (P x) := by
  rw [flip_apply,Symmetry.Flip.twice]

theorem flip_mul (P Q : Whole ν →L[ℂ] Whole ν) :
    flip hν (P*Q) = flip hν P * flip hν Q := by
  ext x : 1
  simp only [flip_apply,mul_apply_eq_comp,Symmetry.Flip.twice]

private theorem swap_add (v w : Site) :
    Symmetry.Flip.swap.lattice (v+w) =
      Symmetry.Flip.swap.lattice v + Symmetry.Flip.swap.lattice w := by
  funext j
  fin_cases j <;> rfl

private theorem spatial_covariant (v : Site) (hv : v 0 = 0) (x : Whole ν) :
    J (spatial hν v hv x) =
      spatial hν (Symmetry.Flip.swap.lattice v) ((Symmetry.Flip.swap.lattice_time v).trans hv) (J x) := by
  let e := Symmetry.Flip.swap.lattice
  have hflip := Symmetry.Flip.swap.preserving hν
  have hshift := Thermal.Bond.shift_preserves hν (e v)
  apply Subtype.ext
  apply Lp.ext
  calc
    _ =ᵐ[ν.toMeasure] fun σ => x.val (shift v (σ ∘ e)) :=
      (Symmetry.Flip.swap.unitary_ae hν _).trans
        (hflip.quasiMeasurePreserving.ae_eq_comp (spatial_ae hν v hv x))
    _ =ᵐ[ν.toMeasure] fun σ => x.val (shift (e v) σ ∘ e) :=
      .of_forall fun σ => congrArg x.val (funext fun j => congrArg σ (swap_add v j))
    _ =ᵐ[ν.toMeasure] _ :=
      ((spatial_ae hν (e v) _ (J x)).trans
        (hshift.quasiMeasurePreserving.ae_eq_comp (Symmetry.Flip.swap.unitary_ae hν x))).symm

theorem spatial_flip (v : Site) (hv : v 0 = 0) :
    flip hν (spatial hν v hv) =
      spatial hν (Symmetry.Flip.swap.lattice v) ((Symmetry.Flip.swap.lattice_time v).trans hv) := by
  ext x : 1
  rw [flip_apply,spatial_covariant,Symmetry.Flip.twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
