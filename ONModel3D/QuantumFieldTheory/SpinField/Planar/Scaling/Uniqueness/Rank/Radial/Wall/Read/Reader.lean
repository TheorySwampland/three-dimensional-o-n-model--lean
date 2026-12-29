module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reflected
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The radial reader at an arbitrary inner radius uses the original
heat normalization and the same underlying sequence of magnetic laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Stress.Shear.Net.Window (Atom radial reflected)
open Equator.Law (dimension)
open Equator.Rigid (Growth Measured normalized_regular)

def Reader (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (sc : Scales Q Δ)
    (s : Spacing) (x : space Q Δ) : Prop :=
  ∃ w : Magnetic Q, Origin ν hS f hu p s w ∧
    (∀ hm : Collision.HasProducts (normalizedLaw Q), Represents Q Δ (back sc s w) x hm) ∧
    ‖x‖ = ‖back sc s w‖

theorem reader (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (hK : 0 < K) (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) (ht : s.val ≤ 1) :
    ∃ x : space Q (dimension f Q), Reader ν hS f h.pos p sc s x ∧
      ‖x‖ ≤ K * (s.val/8)^(-ρ) := by
  obtain ⟨w,hn,ho⟩ := origin hν hS h hk hK hm ht
  have hi := ho.inside hν hS hf h hk sc hK hm ht
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hf h.cluster
  have hpos : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hreg := (normalized_regular hν hS hf h.cluster hu).1
  have hh := hg.normalized_moments hν hS hf h.cluster sc
  have hc := conformal hν hS hf hw h.cluster
  have hp : Planar.Recovery.Layer.Match.Sphere.Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  have hgeom := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  obtain ⟨V,hV,hV'⟩ := represent hpos hreg hh hc hp hgeom hi (restrict_measurable _ _)
  exact ⟨V,⟨w,ho,fun _ => hV,hV'⟩,hV'.trans_le ((back_norm sc s w).trans hn)⟩

theorem equal_of_reads {x y : space Q Δ}
    (hc : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (h : ∀ a : Word, ⟪x,radial (normalizedKernel Q) Δ (atom a).val⟫_ℝ =
      ⟪y,radial (normalizedKernel Q) Δ (atom a).val⟫_ℝ) :
    x = y := by
  let z := x-y
  obtain ⟨N,a,c,hr⟩ := image_exact hc (innerSL ℝ z) z
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
  change ⟪z,z⟫_ℝ = 0
  change ⟪z,∑ i, c i • Word.vector (magneticExtension (normalizedKernel Q)) Δ (a i)⟫_ℝ =
    ⟪z,z⟫_ℝ at hr
  rw [← hr,inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he := h (a i)
  rw [Stress.Shear.Net.Window.radial_eq hc (show (atom (a i)).val.valid from (a i).valid)] at he
  rw [real_inner_smul_right,inner_sub_left]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr he)

variable {x y : space Q Δ} {sc : Scales Q Δ}

theorem Reader.flow (hν : IsFreeBoundaryState betaChi ν)
    (hp : Collision.HasProducts (normalizedLaw Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hs : s.val ≤ 1)
    (hx : Reader ν hS f hu p sc t x)
    (hy : Reader ν hS f hu p sc (Dilation.mesh s t) y) :
    flow (magneticExtension (normalizedKernel Q)) Δ s.val y = x := by
  obtain ⟨w,hw,hw',_⟩ := hx
  obtain ⟨v,hv,hv',_⟩ := hy
  apply equal_of_reads hg.conformal
  intro a
  obtain ⟨b,hb,hb'⟩ := reflected_flow sc hp hg hs a
  have hi := (reflected_value hp (atom a) Δ).measurable
    (Dual.remote_out (block_inside Q (atom a)) Δ)
  rw [Stress.Insertion.Radial.flow_symm hg.conformal hg.bounded
    (show Stress.Insertion.Radial.UnitRadius s.val from ⟨s.property,hs⟩),
    ← hb,← hv' hp b,← hw' hp (atom a),hb']
  exact Origin.agrees hν sc hs hw hv hi

theorem Reader.first (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hp : Collision.HasProducts (normalizedLaw Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hx : Reader ν hS f h.pos p sc unit x)
    (hy : Realization Q Δ ρ v y)
    (hv : StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v) :
    x = y := by
  obtain ⟨w,hw,hx',_⟩ := hx
  have he := hw.first hν hS h hk sc hv hy.wall
  apply equal_of_reads hg.conformal
  intro a
  rw [← hx' hp (atom a),he,hy.represents hp (atom a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
