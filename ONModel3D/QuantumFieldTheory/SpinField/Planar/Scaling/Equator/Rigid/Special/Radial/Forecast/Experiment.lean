module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Mean
import Mathlib.Tactic.Linarith

/-! A common physical realization with a central signed input.
The mesh has a reserve factor of two in the initial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)

structure Experiment (u : Ultrafilter ℕ) (P : Fiber) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  ν : ProbabilityMeasure (SpinConfiguration 2)
  free : IsFreeBoundaryState betaChi ν
  F : LatticeFamily
  φ : RealTest
  Q : FieldLaw 2
  raw : IsRawField F
  probe : φ ≠ 0
  fixed : ∀ t, Equator.Orbit.timeAct φ t Q = Q
  Δ : ℝ
  scales : Critical.Interaction.Scales Q Δ
  dimension : 0 ≤ Δ
  system : Selection.Letter.Packet.Field.Radial.System Q Δ
  tensor : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)
  stress : Traction.Stress system tensor
  W : Fin 3 → Fin 3 → Table
  κ : ℝ
  M : ℝ
  δ : ℝ
  templates : Templates free F φ system tensor W κ M δ
  b : ℝ
  mesh : Mesh ν F φ Q (2*b)
  N : ℕ → ℕ
  r : ℕ → ℕ
  X : ℕ → Observable
  A : ℝ
  setup : Setup mesh u N r X A
  ratio : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b)
  C : Frame P (u : Filter ℕ)
  j : P.E →ₗᵢ[ℝ] H
  p : ℝ → H →L[ℂ] H
  J : Conjugation H
  l : Flow (Motion H)
  heats : Heats J l p
  planes : Planes C N j p

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

theorem positive : 0 < E.b := by linarith only [E.setup.size]

theorem cluster : E.Q ∈ clusterLaws E.ν E.F E.φ :=
  ⟨E.mesh.spacing,E.mesh.vanishing,E.mesh.law⟩

def family : Table →ₗ[ℝ] (ℕ → Observable) := join E.free E.mesh E.X

theorem family_apply (Z : Table) (i : ℕ) :
    E.family Z i = E.X i * E.mesh.read E.free Z i := rfl

def ready (t : ℝ) (Z : Table) : Prop :=
  ∃ (q : ℕ → ℕ) (d M : ℝ), 0 < d ∧
    Tendsto (fun i => (q i:ℝ)/E.N i) u (𝓝 d) ∧ 0 < M ∧
    Thermal.Exclusion.Detection.Mixing.Priced ↑u q (E.family Z) M ∧ 32*d ≤ t

def test (t : ℝ) (Z : Table) := atPlane E.C E.N E.j t (E.family Z)

theorem test_apply {Z : Table} (ht : 0 < t) (h : Reading E.C E.N E.j (E.family Z) t x) (y : H) :
    E.test t Z y = (⟪x,y⟫_ℂ).re := atPlane_apply E.planes.top ht h _

theorem ready.reads {E : Experiment u P H} {Z : Table} (h : E.ready t Z) :
    ∃ y, Reading E.C E.N E.j (E.family Z) t y := by
  obtain ⟨_,_,_,hd,hq,hM,hp,ht⟩ := h
  obtain ⟨y,hy,_⟩ := E.planes.reads hd hq hM hp ht
  exact ⟨y,hy⟩

structure Witness (t : ℝ) (x : H) (Λ : Table →ₗ[ℝ] ℝ) : Prop where
  view : View E.free E.F E.φ E.system E.tensor E.W E.κ E.M E.δ (2*E.b) Λ
  apply : ∀ Z, E.ready t Z → Λ Z = E.test t Z x

variable [CompleteSpace P.E] [CompleteSpace H]

theorem witness (t : ℝ) (hv : Backward E.p v) : ∃ Λ, E.Witness t (v t) Λ := by
  obtain ⟨L,hL⟩ := functional E.C E.N E.j v
  have ho := observer E.free E.setup E.planes E.heats hv hL
  refine ⟨L.comp E.family,⟨E.raw,E.probe,E.fixed,E.cluster,E.scales,E.dimension,
    E.setup.size,E.stress,E.templates,ho⟩,?_⟩
  intro Z hZ
  obtain ⟨y,hy⟩ := hZ.reads
  obtain ⟨_,_,_,hd,hq,hM,hp,ht⟩ := hZ
  rw [E.test_apply (by linarith) hy]
  exact hL _ _ (backward_pair E.heats hv E.planes hd hq hM hp ht hy)

theorem dense (t : ℝ) : Dense {x | ∃ Λ, E.Witness t x Λ} := by
  refine (backward_dense E.heats t).mono ?_
  rintro _ ⟨v,hv,rfl⟩
  exact E.witness t hv

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
