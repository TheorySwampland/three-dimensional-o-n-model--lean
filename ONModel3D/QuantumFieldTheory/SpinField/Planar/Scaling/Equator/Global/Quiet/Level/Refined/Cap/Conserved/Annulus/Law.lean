module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Word
import Mathlib.Tactic.Linarith

/-! The separated Wick bound for the normalized kernel at the chosen cluster supplies the radial insertion estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus

open Critical QFTInfra.Foundation Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress (magneticExtension)
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {z : Point 2}
local notation "K₀" => normalizedKernel Q
local notation "G₀" => magneticExtension (normalizedKernel Q)
variable (s : System Q Δ)


open Collision (powerKernel)

structure WickLaw (Q : FieldLaw 2) (Δ : ℝ) : Prop where
  lower : 1/2 < Δ
  upper : Δ < 3/4
  bound : ∀ {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n}, Function.Injective x →
    normalizedKernel Q n l x ≤ pairSum (sameColor l
      (fun i j => powerKernel Δ (x i) (x j))) Finset.univ

include s in
theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) : WickLaw Q Δ := by
  obtain ⟨η,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hh,hu,_⟩ := hg.calibrated hν hS hp hQ (Selection.Meet.Restart.scales s.covariance)
  obtain ⟨M,W,hr,hk⟩ := Rigid.normalized_reconstruction hν hS hp hQ hu
  have hw := (Rigid.normalized_regular hν hS hp hQ hu).2.2
  refine ⟨by linarith only [hl,hg.gap],by linarith only [hh,hg.gap],?_⟩
  intro n l x hx
  refine (Thermal.Crossing.word_wick hr.1 hk hw l x hx).2.trans_eq ?_
  let C := sameColor l (fun i j => normalizedKernel Q 2 ![0,0] ![x i,x j])
  let D := sameColor l (fun i j => powerKernel Δ (x i) (x j))
  have he (i j : Fin n) (hij : i ≠ j) : C i j = D i j := by
    simp only [C,D,sameColor,s.geometry.pair 0 0 _ _ (hx.ne hij),ite_true]
    rfl
  exact tendsto_nhds_unique tendsto_const_nhds
    (Thermal.Crossing.contractions (C := fun _ => C) (D := D)
      (fun i j hij => tendsto_const_nhds.congr fun _ => (he i j hij).symm) Finset.univ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus
end
