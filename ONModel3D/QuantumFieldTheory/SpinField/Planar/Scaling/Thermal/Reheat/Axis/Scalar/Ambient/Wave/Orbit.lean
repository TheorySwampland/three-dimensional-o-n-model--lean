module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Form

/-! The physical stress has smooth heat orbits and isotropic pairings on the full thermal family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave

open Critical Filter MeasureTheory QFTInfra.Foundation
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le fraction_succ fraction_bound)
open Entry (block scale count_one)
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Divergence.Field
  (Covariant point spatial point_move future_of_local complexify_inner complexify_mirror timeFlip
    timeFlip_point timeSign)
open Equator.Rigid.Special.Axis.Divergence.Slice (complexify complexify_ae complexify_norm)
open Equator.Rigid.Special.Axis.Divergence.Local (cool cool_bound)
open Equator.Rigid.Special.Axis.Divergence.Radial (Plane Shifts)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Carrier (Realizes mirror_preserving)
open Surface.Lift (Cut)
open scoped Topology InnerProductSpace Matrix

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design}

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {T : Probe.Traces hm}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {B : Cut → E →L[ℂ] E} {Ω : E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C Ω B J V)

open Equator.Rigid.Special.Axis.Divergence.Field
  (paired Isotropic oneForm orbit_differentiable oneForm_orbit oneForm_spherical)
open scoped ContDiff

include A in
theorem small_at {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ j in atTop, radius d j ≤ ρ := by
  filter_upwards [A.room,eventually_small A hρ] with j ⟨h,_⟩ hj
  have hp := Real.rpow_nonneg (fraction_pos j).le (A.δ/4)
  linarith only [h,hj,hp]

omit [CompleteSpace E] in
theorem symmetric (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (d : Design)
    (x : Point 2) (i t : Fin 3) : stress J d x i t = stress J d x t i := by
  unfold stress wave block
  apply congrArg (limUnder atTop)
  funext j
  apply congrArg (value J)
  exact Divergence.Field.entry_symm d.window (Grid.heights d.k d.height)
    d.k (count_one d) (scale j) x i t

def flux (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (d : Design) :=
  oneForm (stress J d)

include A R

theorem orbit (i t : Fin 3) :
    Radial.Orbit C V (fun q => stress J d (point q) i t) where
  moves q hq s hs y := by
    have hx : 0 < point q 0 := hq
    have hy : 0 < point (q.1+s,q.2+y) 0 := add_pos_of_pos_of_nonneg hx hs
    have h₁ := stress_limit A R hy i t
    have h₂ := ((V y * cool C s).continuous.tendsto _).comp (stress_limit A R hx i t)
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    filter_upwards [small_at A hx] with j hj
    rw [point_move]
    exact (moves A R hj hs y i t).symm

theorem differentiable {x : Point 2} (hx : 0 < x 0) (i t : Fin 3) :
    DifferentiableAt ℝ (fun z => stress J d z i t) x :=
  orbit_differentiable R.wick.clock R.shifts (orbit A R) hx i t

theorem flux_orbit (i : Fin 3) : Radial.Orbit C V (flux J d i) :=
  oneForm_orbit R.wick.clock R.shifts (orbit A R) i

theorem pairing {x y : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) (u v w q : Point 2) :
    Tendsto (fun j => ((⟪paired (block d Q j) 0 (timeFlip *ᵥ u) (timeFlip *ᵥ v),
        paired (block d Q j) (y - timeFlip *ᵥ x) w q⟫_ℝ : ℝ) : ℂ)) atTop
      (𝓝 ⟪paired (stress J d) x u v,paired (stress J d) y w q⟫_ℂ) := by
  have hlim {x : Point 2} (hx : 0 < x 0) (u v : Point 2) :
      Tendsto (fun j => paired (wave J d j) x u v) atTop (𝓝 (paired (stress J d) x u v)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (stress_limit A R hx i j).const_smul (u i * v j)
  have hwave (j : ℕ) (x u v : Point 2) :
      paired (wave J d j) x u v = value J (paired (block d Q j) x u v) := by
    let L := (J.restrictScalars ℝ).comp (complexify Q)
    change _ = L _
    simp only [paired,map_sum,map_smul]
    rfl
  refine ((hlim hx u v).inner (𝕜 := ℂ) (hlim hy w q)).congr' ?_
  filter_upwards [small_at A hx,small_at A hy] with n h₁ h₂
  have hc := A.covariant n
  have hfut {x : Point 2} (hx : radius d n ≤ x 0) (u v : Point 2) :
      complexify Q (paired (block d Q n) x u v) ∈ Recovery.Plane.futureSpace Q := by
    simp only [paired,map_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    have h := (Recovery.Plane.futureSpace Q).smul_mem ((u i * v j : ℝ) : ℂ) (A.future hx i j)
    rwa [Complex.coe_smul] at h
  rw [hwave,hwave,value_inner R (hfut h₁ u v) (hfut h₂ w q),hc.paired_flip,hc.paired_pair]

theorem isotropic : Isotropic (stress J d) := by
  intro O hO x y x' y' hx hy hx' hy' hs u v u' v' w q hu' hv'
  have h₁ := pairing A R hx' hy' u' v' (O *ᵥ w) (O *ᵥ q)
  have h₂ := pairing A R hx hy u v w q
  refine tendsto_nhds_unique h₁ (h₂.congr fun j => ?_)
  rw [hs,hu',hv',(A.covariant j).paired_invariant O hO]

theorem spherical : Radial.Spherical (flux J d) :=
  oneForm_spherical (isotropic A R) fun _ hx i j => differentiable A R hx i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
