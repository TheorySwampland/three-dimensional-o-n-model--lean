module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Reset
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board
import Mathlib.Tactic.FinCases

/-! The physical plane net on any realizing grid is determined by the field law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Thermal.Dose.Transport.Physical (upper upper_origin exists_recorded_board)
open UniqueCFT.Entropy.Notch (Outer)
open UniqueCFT.Entropy.Planar (represent)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : FieldLaw 2} {G : Ground H} {G' : Ground K}

/-- The data at time zero used to compare physical nets. -/
def Presented (μ : FieldLaw 2) (G : Ground H) : Prop :=
  ∃ a : Face μ H, Prepared a ∧ Outer a.net ∧ a.Ω = G.vacuum ∧
    ∀ X : Set ℂ, IsOpen X → planeNet G.net X = a.net X

theorem Presented.compare (h : Presented μ G) (h' : Presented μ G') :
    ∃ U : H ≃ₗᵢ[ℂ] K, U G.vacuum = G'.vacuum ∧
      ∀ X : Set ℂ, IsOpen X → represent U (planeNet G.net X) = planeNet G'.net X := by
  obtain ⟨a, ha, oa, ea, pa⟩ := h
  obtain ⟨b, hb, ob, eb, pb⟩ := h'
  obtain ⟨U, hu, _, hl, _⟩ := (ha.atlas hb).unitary
  refine ⟨U, by rwa [← ea, ← eb], fun X hX => ?_⟩
  rw [pa X hX, pb X hX]
  exact hl.plane oa ob hX

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu

include r in
theorem physical_presentation :
    Presented μ (Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he) := by
  let f : Face μ (Hilbert hν v₀ τ) := {
    net := localNet hν v₀ τ
    D := Planar.Recovery.Plane.Arm.Diagonal.net (Light.Plane.realize hν v₀ τ) (localNet hν v₀ τ)
      (j r hν hS ha hl hn hu v₀ ht he)
    cone := upper hν hW τ
    j := j r hν hS ha hl hn hu v₀ ht he
    Ω := origin hν v₀ τ
    sector := Lower.Frame.sector r hν hS ha hl hn hu hW ht he
    masa := (Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he).masa
    positive := upper_origin hν hW τ }
  refine ⟨f, ?_, Planar.Recovery.Plane.Physical.outer hν hS ha hl hn hu hW ht he, rfl, ?_⟩
  · intro g u hv C
    obtain ⟨A, B, oA, oB, bA, bB, cA, cB, hd, _, _⟩ := hv.windows {0} (fun _ => Set.univ)
      fun _ => ⟨isOpen_univ, Set.subset_univ _⟩
    have hc : ({0} : Set (Fin 2))ᶜ = {1} := by
      ext i
      fin_cases i <;> simp
    have hh := Lower.Frame.holes_physical r hν hS ha hl hn hW ht he hv (I := {0}) (Set.singleton_nonempty 0)
      (by rw [hc]; exact Set.singleton_nonempty 1) oA oB bA bB cA cB hd
    rw [hc, Lower.Frame.group_singleton, Lower.Frame.group_singleton] at hh
    exact exists_recorded_board r hν hS ha hl hn hu hW ht he hh C
  · exact fun _ hX => (Rigid.Special.Axis.Trace.actual_grid hν hS ha hl hn hu hW ht he).plane hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
