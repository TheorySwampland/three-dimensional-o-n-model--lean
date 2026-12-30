module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The reflected diagonal correlation estimate controls spatial
displacements uniformly after a positive heat time. Only reflection
positivity of the current row is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row area)
open Light.Plane (atom)
open Recovery.Plane.Cone (transverse_plane offset offset_eq moments correlation realAtom
  realAtom_test realAtom_ae realAtom_depends normal_bound_of_span diagonal_normal
  correlation_bounds diagonal_moments remove)

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

private theorem star_U (i : Fin 2) :
    star (U β i) = spatial β (-(Pi.single i.succ 1)) (by rw [Pi.neg_apply, transverse_plane, neg_zero]) :=
  spatial_adjoint β _ (transverse_plane i 1)

theorem unitary_left (i : Fin 2) : star (U β i) * U β i = 1 := by
  rw [star_U, U, spatial_add]
  simp only [neg_add_cancel, spatial_zero]

theorem unitary_right (i : Fin 2) : U β i * star (U β i) = 1 := by
  rw [star_U, U, spatial_add]
  simp only [add_neg_cancel, spatial_zero]

theorem forward_commute (i : Fin 2) : Commute (forward β) (U β i) :=
  (spatial_forward β _ (transverse_plane i 1)).symm

theorem moments_offset (i : Fin 2) (L m : ℕ) (x : Whole β) (p q : ℕ) :
    moments (forward β) (U β i) L m x p q =
      (inner ℂ x.val (bulkTranslate β (offset i L m p q) x.val)).re := by
  let A := forward β
  let W := U β i
  have hAW : Commute A W := forward_commute β i
  have hAS : Commute A (star W) := by
    rw [show star W = _ from star_U β i]
    exact (spatial_forward β _ (by rw [Pi.neg_apply, transverse_plane, neg_zero])).symm
  have hplus : (A^2*W^2)^p = A^(2*p)*W^(2*p) := by
    rw [(hAW.pow_pow 2 2).mul_pow, pow_mul A, pow_mul W]
  have hminus : (A^2*(star W)^2)^q = A^(2*q)*(star W)^(2*q) := by
    rw [(hAS.pow_pow 2 2).mul_pow, pow_mul A, pow_mul (star W)]
  have hfactor : A^(4*m*L)*((A^2*W^2)^p*(A^2*(star W)^2)^q) =
      A^(4*m*L + 2*p + 2*q)*(W^(2*p)*(star W)^(2*q)) := by
    rw [hplus, hminus, (hAW.symm.pow_pow (2*p) (2*q)).mul_mul_mul_comm,
      ← pow_add, ← mul_assoc, ← pow_add, Nat.add_assoc]
  have hspace : ((W^(2*p)*(star W)^(2*q)) x).val =
      bulkTranslate β ((2*p) • (Pi.single i.succ 1 : Site) + (2*q) • (-(Pi.single i.succ 1 : Site))) x.val := by
    change (((U β i)^(2*p)*(star (U β i))^(2*q) : Whole β →L[ℂ] Whole β) x).val = _
    rw [star_U, U, spatial_pow, spatial_pow, spatial_add, spatial_val]
  change (inner ℂ x ((A^(4*m*L)*((A^2*W^2)^p*(A^2*(star W)^2)^q)) x)).re = _
  rw [hfactor]
  change (inner ℂ x ((forward β ^ (4*m*L + 2*p + 2*q)) ((W^(2*p)*(star W)^(2*q)) x))).re = _
  rw [forward_pow, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← bulkTranslate_time, hspace, bulkTranslate_add, offset_eq]
theorem bulk_pair {x : Whole β} {F : Config → ℝ}
    (hx : ⇑x.val =ᵐ[μ] fun σ => (F σ : ℂ)) (b : Site) :
    ⟪x.val,bulkTranslate β b x.val⟫_ℂ =
      ((∫ σ, F σ * F (shift b σ) ∂μ : ℝ) : ℂ) := by
  have ht := shift_preserves β b
  have he := (bulkTranslate_ae β b x.val).trans (ht.quasiMeasurePreserving.ae_eq_comp hx)
  rw [L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hx,he] with σ h₁ h₂
  rw [h₁,h₂,Function.comp_apply,RCLike.inner_apply',Complex.conj_ofReal,Complex.ofReal_mul]

variable {s : Finset Bit}

theorem moments_atom (i : Fin 2) (L m : ℕ) (x : Row s) :
    moments (forward β) (U β i) L m (atom (XY.freeState β) x) = correlation (XY.freeState β) (realAtom x) i L m := by
  funext p q
  rw [moments_offset,bulk_pair β (realAtom_ae (XY.freeState β) x),Complex.ofReal_re]
  rfl
theorem forward_self : IsSelfAdjoint (forward β) :=
  (ContinuousLinearMap.star_eq_adjoint _).trans (forward_adjoint β)

/-- Only one positive lattice gap is needed. No compactness of the
whole-plane transfer is used. -/
theorem diagonal (i : Fin 2) (L : ℕ) (hL : 0 < L) :
    ‖(1 - (forward β)^2 * (U β i)^2) * (forward β)^(2*(8*L))‖ ≤
      4096 / ((L:ℝ)+1) := by
  have ha := forward_self β
  have hu := unitary_left β i
  have hu' := unitary_right β i
  have hc := forward_commute β i
  apply normal_bound_of_span (diagonal_normal ha hu hu' hc (8*L)) (by positivity)
    (Light.Plane.atom_dense (XY.freeState β))
  rintro _ ⟨s,x,rfl⟩
  obtain ⟨C,hC,ht⟩ := correlation_bounds (Length.input β).reflected
    (area s).finite_toSet (realAtom_test x) (realAtom_depends x) i L hL
  refine ⟨C, ?_⟩
  filter_upwards [ht] with m hm
  rw [diagonal_moments ha hu hu' hc,moments_atom]
  exact (le_abs_self _).trans (Recovery.Plane.Cone.Mixed.equal _ m L hC hm.1 hm.2.1 hm.2.2 0 0)
theorem U_norm (i : Fin 2) : ‖U β i‖ ≤ 1 :=
  spatial_opNorm_le β _ (transverse_plane i 1)

theorem U_sq_norm (i : Fin 2) : ‖U β i ^ 2‖ ≤ 1 := by
  rw [U_sq]
  exact spatial_opNorm_le _ _ _

/-- One horizontal displacement of two sites, after sixteen lattice
time steps per unit of smoothing. -/
theorem bound (i : Fin 2) (L : ℕ) (hL : 0 < L) :
    ‖(1 - U β i ^ 2) * (forward β)^(2*(8*L))‖ ≤ 8192 / ((L:ℝ)+1) := by
  have hp : ((forward β)^2).IsPositive := by
    rw [pow_two]
    exact step_positive β
  refine (remove (forward_self β) hp (U_sq_norm β i)
    (unitary_left β i) (unitary_right β i) (forward_commute β i) _).trans ?_
  rw [show (8192:ℝ) = 2 * 4096 by norm_num,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (diagonal β i L hL) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone
end
