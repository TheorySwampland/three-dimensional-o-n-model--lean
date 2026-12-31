module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Cell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Cell

/-! Localize Gevrey derivatives of the thermal primitive on a physical cell. -/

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
    {C : ℂ → E →L[ℂ] E} {B : Cut → E →L[ℂ] E} {G : UniqueCFT.Modular.Inclusion.Ground E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Critical.Rotation.Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C G.vacuum B J V)

open Equator.Loop.Time.Light.Plane (rectangle)

open Equator.Rigid.Special.Axis.Divergence.Local
  (products Dominated spread times Gevrey order placed lifted_vanish)
open Equator.Rigid.Special.Axis.Divergence.Radial (translate raised translate_moves)
open Equator.Rigid.Special.Axis.Turn (Event)
open Stress.Fixed
open scoped Topology ContDiff ComplexConjugate

open Critical.Rotation (EnergyPoint)
open Equator.Rigid.Special.Axis.Divergence.Field
  (divergence_eq point_time point_side oneForm small_rectangle)
open Equator.Rigid.Special.Axis.Margin (location)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open Equator.Rigid.Special.Axis.Divergence.Radial (cell cell_move spread_closed lower location_add location_lower)
open Equator.Rigid.Special.Axis.Vacuum (network)

include A R

theorem source : Radial.Source C V (flux J d) (sheet J d) where
  orbit i j := orbit A R _ _
  divergence j b hb := by
    let T := stress J d
    let x := point (b,0)
    let l := Equiv.swap 1 2 j
    have hT : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x :=
      differentiable A R hb
    let D (i : Fin 3) := fderiv ℝ (fun y => T y i l) x (Pi.single i 1)
    have hD : Divergence.Field.divergence T x (Pi.single l 1) = ∑ i, D i := by
      rw [divergence_eq hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj,zero_smul]) (by simp),
        Pi.single_eq_same,one_smul]
    have hd (i : Fin 3) : HasDerivAt (fun s : ℝ => T (x + s • Pi.single i 1) i l) (D i) 0 :=
      (hT i l).hasFDerivAt.hasLineDerivAt (Pi.single i 1)
    refine hD.trans ?_
    rw [← Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2) D,Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · have h₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      unfold sheet
      rw [h₀]
      exact ((hd 0).congr_of_eventuallyEq (.of_forall fun s =>
        congrArg (fun y => T y 0 l) (point_time (b,0) s))).deriv.symm
    · refine ((hd (Equiv.swap 1 2 i.succ)).congr_of_eventuallyEq (.of_forall fun s => ?_)).deriv.symm
      have hs := point_side (b,0) i s
      simp only [zero_add] at hs
      exact congrArg (fun y => T y (Equiv.swap 1 2 i.succ) l) hs

variable (a : Layout G C V B) (hw : Radial.Form C V (flux J d))
include a hw

theorem flux_cell {σ : Measure EnergyPoint} [SFinite σ] {P : Point 2 → ℝ}
    (hσ : Law P σ) (I : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, I (Embedding.packet hσ z) = Radial.primitive (flux J d) (z.1.val,z.2))
    {δ : ℝ} (hδ : 0 < δ) {φ : Event → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ p ∈ tsupport φ, ‖p‖ ≤ δ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hg : ∀ i, Gevrey (fun j => ∫ q, |times (along (Radial.direction i) φ) j q|) A₀)
    (e : Event) {v : Lp ℂ 2 σ} (hv : ⇑v =ᵐ[σ] transform (along e φ)) :
    I v ∈ network G (cell (3*δ)) := by
  let L := network G (cell (3*δ))
  have : IsClosed (L.toSubmodule : Set E) := L.isClosed
  let Φ : E →L[ℝ] E ⧸ L.toSubmodule := L.toSubmodule.mkQL
  have hΦ (x : E) : ‖Φ x‖ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le _ x
  have hC := R.wick.clock
  have hR := R.shifts
  have hb := rise_limit A
  refine (Submodule.Quotient.mk_eq_zero L.toSubmodule).mp
    ((source A R).vanish hw hC hR hσ I hJ hφ hc e hv Local.order Φ hb fun i j => ?_)
  obtain ⟨a',b',hout,hin⟩ := small_rectangle hδ
  have hf := along_smooth hφ (Radial.direction i)
  have hfc := along_compact hc (Radial.direction i)
  refine tendsto_map'_iff.mpr (component_vanish A R (a.disk hδ hout)
    (by positivity : 0 < δ/4) hin hf hfc hA₀ (hg i) (half_pos hδ) Φ hΦ ?_ i j)
  intro m D u c hD hu'
  refine (Submodule.Quotient.mk_eq_zero L.toSubmodule).mpr
    (spread_closed (translate_moves hC hR) hf.continuous hfc L fun q hq => ?_)
  have hq' := hs q (along_support φ (Radial.direction i) hq)
  have hlocal := a.placed_network (δ' := 2*δ)
    (by linarith only [hδ] : δ/2 + δ ≤ 2*δ) hD hu' c
  exact a.network_move (fun x hx => cell_move hx (by linarith only [hq'])) hlocal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
