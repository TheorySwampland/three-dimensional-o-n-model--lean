module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Symmetric

/-! The invariant band and its orthonormal coordinates. The full and invariant charts are related by projection and inclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low bandTurn bandTurn_apply)
open Letter.Packet.Field.Annulus.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

namespace Invariant

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Spectrum Q Δ) {κ ι : Type} [Fintype κ] [Fintype ι]
    (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
local notation "U" => sector s.system s.orthogonal 44
local notation "H" => fixed s.system s.orthogonal
local notation "W" => low Q Δ 44

def includeBand : U →L[ℝ] W :=
  (U).subtypeL.codRestrict _ fun x => x.property.1

def reduceBand : W →L[ℝ] U :=
  let _ := sector_finite s.system s.orthogonal 44
  (U).orthogonalProjectionOnto.comp (W).subtypeL

theorem reduce_include (x : U) : reduceBand s (includeBand s x) = x := by
  have := sector_finite s.system s.orthogonal 44
  exact (U).orthogonalProjectionOnto_mem_subspace_eq_self x

theorem include_reduce {x : W} (hx : x.val ∈ H) : includeBand s (reduceBand s x) = x := by
  let y : U := ⟨x.val,x.property,hx⟩
  have he : includeBand s y = x := rfl
  exact (congrArg (includeBand s) (reduce_include s y)).trans he

/-- Projection onto the invariant coordinates. -/
def fold : (κ → ℝ) →L[ℝ] ι → ℝ :=
  (chart u).toContinuousLinearMap.comp ((reduceBand s).comp (chart e).symm.toContinuousLinearMap)

/-- Inclusion from invariant coordinates. -/
def spread : (ι → ℝ) →L[ℝ] κ → ℝ :=
  (chart e).toContinuousLinearMap.comp ((includeBand s).comp (chart u).symm.toContinuousLinearMap)

theorem retract (a : ι → ℝ) : fold s e u (spread s e u a) = a := by
  change chart u (reduceBand s ((chart e).symm (chart e (includeBand s ((chart u).symm a))))) = a
  rw [ContinuousLinearEquiv.symm_apply_apply,reduce_include,ContinuousLinearEquiv.apply_symm_apply]

theorem expand {x : W} (hx : x.val ∈ H) :
    spread s e u (fold s e u (chart e x)) = chart e x := by
  change chart e (includeBand s ((chart u).symm
    (chart u (reduceBand s ((chart e).symm (chart e x)))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,include_reduce s hx]

/-- The symmetry needed on either column of the templates. -/
def Intertwines (T : W →L[ℝ] space Q Δ) : Prop :=
  ∀ (j : Group3) x, action s.system s.orthogonal j (T x) =
    T (bandTurn s.system s.orthogonal j x)

variable {T : low Q Δ 44 →L[ℝ] space Q Δ}

theorem writes (h : Intertwines s T) (a : ι → ℝ) :
    Coordinate.synth e T (spread s e u a) ∈ H := by
  let y := (chart u).symm a
  change T ((chart e).symm (chart e (includeBand s y))) ∈ H
  rw [ContinuousLinearEquiv.symm_apply_apply]
  intro j
  have he : bandTurn s.system s.orthogonal j (includeBand s y) = includeBand s y :=
    Subtype.ext (y.property.2 j)
  rw [h,he]

theorem reads [FiniteDimensional ℝ (low Q Δ 44)] (h : Intertwines s T) (x : H) :
    (adjoint T x.val).val ∈ H := by
  intro j
  let y := adjoint T x.val
  let z := bandTurn s.system s.orthogonal j y
  have hd : ⟪z,z⟫_ℝ = ⟪y,y⟫_ℝ :=
    (action s.system s.orthogonal j).inner_map_map y.val y.val
  have he : ⟪y,z⟫_ℝ = ⟪y,y⟫_ℝ := by
    change ⟪adjoint T x.val,z⟫_ℝ = ⟪adjoint T x.val,y⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
    unfold z
    rw [← h]
    have hh := (action s.system s.orthogonal j).inner_map_map x.val (T y)
    rw [x.property j] at hh
    exact hh
  have hz : z = y := by
    apply sub_eq_zero.mp
    refine inner_self_eq_zero.mp (show ⟪z-y,z-y⟫_ℝ = 0 from ?_)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm y z,hd,he]
    simp only [sub_self]
  exact congrArg Subtype.val hz

end Invariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
