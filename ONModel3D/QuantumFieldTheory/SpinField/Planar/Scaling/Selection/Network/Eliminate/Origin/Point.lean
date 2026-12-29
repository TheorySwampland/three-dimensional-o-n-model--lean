module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point

open Critical Filter MeasureTheory NonGaussian Stress
open QFTInfra.Foundation
open Stress.Fixed (prediction)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Equator.Rigid (normalizedLaw axialUnit)
open Stress.Insertion.Radial (Word)
open Sample (outsideSites)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {R M : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hR : 0 < R) (hsmall : R < 1/64)
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    (X : ∀ i, Wall.Test (r i)) (hM : 0 ≤ M)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)

open Stress.Multiple.Expansion.Window (Block placeTest kelvin window)
open Stress.Shear.Net.Window (raw radial_eq reflected interior_of_valid)
open Letter.Packet.Field.Radial (System interior inward inward_inner)
open Equator.Rigid (normalizedKernel)
open Recovery.Layer.Match.Sphere (unit place_unit)

variable {Δ t : ℝ} {P : interior Q 0 unit}

private theorem radial_pairing (s : System Q Δ) (P : interior Q 0 unit) (w : Word) (n : ℕ) :
    ⟪P.val,raw s.regular.products ⟨w.length,w.label,Bump.exterior Δ w n⟩⟫ =
      ⟪inward s 0 unit P,
        window (magneticExtension (normalizedKernel Q)) Δ w.label (Bump.test w n)⟫ := by
  let b : Block := ⟨w.length,w.label,Bump.test w n⟩
  have hb : b.valid := Bump.test_valid w n
  have he : (b.invert Δ).place Δ unit 0 = ⟨w.length,w.label,Bump.exterior Δ w n⟩ := by
    have hf : placeTest Δ unit 0 ∘ (kelvin Δ ∘ Bump.test w n) = Bump.exterior Δ w n :=
      funext fun i => place_unit Δ _
    exact congrArg (Block.mk w.length w.label) hf
  have hp := inward_inner s 0 unit P ⟨b,interior_of_valid hb⟩
  simpa only [reflected,he,radial_eq s.geometry.conformal hb] using hp

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {N : ℕ → ℕ} {U : Ultrafilter ℕ}

include hν hS hp hQ ha hl hR hsmall hr X hM hx in
/-- Each fixed point row is determined by the same ordinary magnetic
representative as the smooth exterior polynomials. -/
theorem limit (q : Recovery.Plane.Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => Recovery.Strong.Mesh.field S (axialUnit hν) (a i)))
    (ht : t < 1/4) (hn : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (hu : (U : Filter ℕ) ≤ atTop) (s : System Q Δ)
    (hP : Presents ν (fun i => (X i).val) ρ π G N U P)
    (v : Sample.Exterior) :
    Tendsto (fun i => ∫ σ, (Sample.outerWord hν (a i) Δ v.val).val σ *
      (X i).val σ ∂ν.toMeasure)
      (U : Filter ℕ) (𝓝 ⟪pointVector Q Δ v,inward s 0 unit P⟫) := by
  let w := v.val
  let b (n : ℕ) : Block := ⟨w.length,w.label,Bump.exterior Δ w n⟩
  let L (n : ℕ) := ⟪P.val,raw s.regular.products (b n)⟫
  have hL : Tendsto L atTop (𝓝 ⟪pointVector Q Δ v,inward s 0 unit P⟫) := by
    let Y := inward s 0 unit P
    rw [real_inner_comm]
    have hc := (innerSL ℝ Y).continuous.tendsto (pointVector Q Δ v)
    exact (hc.comp (Bump.window_limit s w)).congr fun n =>
      (radial_pairing s P w n).symm
  have hg (n : ℕ) : Tendsto (fun i =>
      Stress.Fixed.Construction.ContactGrid.gridSum (a i) (Grid.weight Δ w n) (kernel hν a X w i))
      (U : Filter ℕ) (𝓝 (L n)) := by
    have hb : (b n).compact := Bump.exterior_compact Δ w n
    have hm := smooth hν hS hp ha hl (Stress.Fixed.tendsto_radius_steps ha hR hr)
      hr hsmall hx q ht hn hu s hP (b n) hb (fun j _ hy => Bump.exterior_support Δ w n j hy)
    exact hm.congr fun i => Grid.sample hS ν (X i).property.1 (axialUnit hν) (a i)
      w.label (Bump.exterior_compact Δ w n)

  obtain ⟨c,hc⟩ := compact hν hS hp hQ ha hl hR hsmall hr X hM hx w hu
  have hi := Grid.identify (A := kernel hν a X w) ha hu hc
    (fun _ hε => uniform hν hS hp hQ ha hl hR hsmall hr X hM hx w hε) hg
  rw [tendsto_nhds_unique hL hi]
  refine (hc.const_mul _).congr fun i => ?_
  rw [kernel,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (w.scale Δ)⁻¹ * ((X i).val σ * spinWord (axialUnit hν) (a i) w.label
    (outsideSites (a i) w) σ) = (w.scale Δ)⁻¹ * spinWord (axialUnit hν) (a i) w.label
      (outsideSites (a i) w) σ * (X i).val σ
  rw [mul_comm ((X i).val σ),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point
end
