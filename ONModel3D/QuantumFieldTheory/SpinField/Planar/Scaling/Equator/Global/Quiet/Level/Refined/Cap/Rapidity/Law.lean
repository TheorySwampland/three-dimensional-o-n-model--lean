module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Physical

/-! Integration of the rapidity equation uses only the magnetic
projection of the physical quarter vector. The orbit may lie in the
full physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Critical Critical.Interaction Filter Set MeasureTheory
open Planar.Recovery.Plane (space)
open NonGaussian (betaChi)
open Scalar (Test)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Channel (output)
open Cayley (Far)
open Stress.Insertion.Radial (flow turn)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ r t m : ℝ} {d : Scalar.Law Q c Δ} {b : Test Q c}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {s : Radial.System Q Δ} {U : Set ℝ}

local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "fₜ" => Stress.Insertion.Radial.flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

variable {L : ℝ → Uniqueness.Rank.Radial.Wall.Read.space Q Δ →L[ℝ] ℂ}
    {V : Uniqueness.Rank.Radial.Wall.Read.space Q Δ →L[ℝ]
      Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {C : ℝ}
    (h : Joint Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

open Stress.Insertion.Radial (Primary angularVelocity velocity_deriv transverse_bound
  primary_le_band angles)
open Complex (I)
local notation "M" => Primary K₀ Δ m
local notation "A₀" => angles s.geometry.conformal s.geometry.bounded m

open Stress.Insertion.Radial (exists_regular)

include h hν hS hp hQ

theorem law (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : 0 ∈ U) (ht : t ∈ U)
    (hd : Orbit s d U L) (hL : ∀ t ∈ U, ‖L t‖ ≤ C)
    {x : M} (hx : x.val ∈ Mode.core s c) {F G : ℝ → M}
    (hF : F 0 = x) (hG : G 0 = 0)
    (he : ∀ a, HasDerivAt F (-(A₀).Y (G a)) a ∧ HasDerivAt G ((A₀).Y (F a)) a) :
    L t x.val = L 0 (F t).val - I * L 0 (G t).val := by
  obtain ⟨r,hr⟩ := exists_regular
  obtain ⟨V,hv⟩ := Mode.velocity s hr
  have hu : r*r ∈ Ioc (0:ℝ) 1 := hr.radius.mul hr.radius
  let W := (Mode.core s c).comap (M).subtype
  let R (a : ℝ) := (L a).comp (M).subtypeL
  have hb (a : ℝ) (ha : a ∈ U) : ‖R a‖ ≤ C * ‖(M).subtypeL‖ :=
    ((L a).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hL _ ha) (norm_nonneg (M).subtypeL))
  let _ := Ward.Spin.finite s m
  exact integrate (W := W) (A := (A₀).Y) (L := R)
    (fun v hm => stable h hν hS hp hQ d hu hv (x := v) hm)
    hx hF hG he ho hc h₀ ht hb
    (fun v hm a ha => derivative h hν hS hp hQ ho ha hd hL hu hv (x := v) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
