module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Velocity

/-! For a primary the contraction multiplies by a strictly positive
scalar. Cancelling this scalar recovers the opposite infinitesimal
rotation on the uncontracted reading. -/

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

theorem speed (s : Radial.System Q Δ) (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : ∀ x : E, HasDerivAt (fun θ => Stress.Insertion.Radial.turn K₀ Δ 0 2 θ (fₜ r x)) (V x) 0)
    (x : M) :
    V x.val = -(r^m • ((angles s.geometry.conformal s.geometry.bounded m).Y x).val) := by
  have ht := velocity_deriv s.geometry.conformal s.geometry.bounded
    (transverse_bound s.geometry.conformal s.geometry.bounded)
    (by decide : (0:Fin 3) ≠ 2) (primary_le_band _ _ _ x.property)
  change V x.val = -(r^m • -angularVelocity K₀ Δ 0 2 x.val)
  rw [smul_neg,neg_neg]
  refine (hv x.val).unique ((ht.fun_const_smul (r^m)).congr_of_eventuallyEq ?_)
  filter_upwards with θ
  rw [x.property.1 r hr,map_smul]

include h hν hS hp hQ

theorem stable (d : Scalar.Law Q c Δ) (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : ∀ x : E, HasDerivAt (fun θ => Stress.Insertion.Radial.turn K₀ Δ 0 2 θ (fₜ r x)) (V x) 0)
    {x : M} (hx : x.val ∈ Mode.core s c) : ((A₀).Y x).val ∈ Mode.core s c := by
  have he := preserves h hν hS hp hQ s d hr hv hx
  rw [speed s hr hv] at he
  have ht := (Mode.core s c).smul_mem (r^m)⁻¹ ((Mode.core s c).neg_mem he)
  simpa only [neg_neg,inv_smul_smul₀ (Real.rpow_pos_of_pos hr.1 m).ne'] using ht

theorem derivative (ho : IsOpen U) (ht : t ∈ U) (hd : Orbit s d U L)
    (hL : ∀ t ∈ U, ‖L t‖ ≤ C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : ∀ x : E, HasDerivAt (fun θ => Stress.Insertion.Radial.turn K₀ Δ 0 2 θ (fₜ r x)) (V x) 0)
    {x : M} (hx : x.val ∈ Mode.core s c) :
    HasDerivAt (fun a => L a x.val) (-I * L t ((A₀).Y x).val) t := by
  have he := dense h hν hS hp hQ ho ht hd hL hr hv hx
  have hs (z : ℂ) : I * -(r^m • z) = r^m • (-I*z) := by
    rw [mul_neg,mul_smul_comm,neg_mul,smul_neg]
  simp only [x.property.1 r hr,speed s hr hv,map_smul,map_neg,hs] at he
  simpa only [inv_smul_smul₀ (Real.rpow_pos_of_pos hr.1 m).ne'] using
    he.fun_const_smul ((r^m)⁻¹)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
