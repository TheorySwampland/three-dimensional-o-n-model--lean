module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Spectrum

/-! Any two physical grids realizing a common magnetic law have unitarily
equivalent spacetime nets. In particular the disk and ray laws transfer. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le localNet)
open Lower.Surface (field field_le stage section_open)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Rigid.Special.Axis
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Point Translation)
open UniqueCFT.Entropy.Planar (represent)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open scoped Topology

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : FieldLaw 2} {G : Ground H} {G' : Ground K}

def Grid (μ : FieldLaw 2) (G : Ground H) : Prop :=
  Presented μ G ∧ ∃ T : Translation H, Dynamics G T

theorem Grid.equivalent (h : Grid μ G) (h' : Grid μ G') :
    ∃ U : H ≃ₗᵢ[ℂ] K, U G.vacuum = G'.vacuum ∧
      ∀ O : Set Point, represent U (G.net.alg O) = G'.net.alg O := by
  obtain ⟨U, hu, he⟩ := h.1.compare h'.1
  obtain ⟨T, ht⟩ := h.2
  obtain ⟨T', ht'⟩ := h'.2
  exact ⟨U, hu, ht.spacetime ht' hu he⟩

theorem Grid.transfer (h : Grid μ G) (h' : Grid μ G') (hd : DiskLaw G) (hr : Rays G) :
    DiskLaw G' ∧ Rays G' := by
  obtain ⟨_, hu, he⟩ := h.equivalent h'
  exact ⟨transport_disk hu he hd, transport_rays he hr⟩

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

include r in
theorem physical_grid :
    Grid μ (Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he) := by
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  let T := translation hν hW (ht.mono_left hu)
  let M := localNet hν (nested_le U hW) (ht.mono_left hu)
  refine ⟨physical_presentation r hν hS ha hl hn hu hW ht he, T, g.covariant,
    translation_vacuum hν hW (ht.mono_left hu), MagneticNet.Null.spectrum hν hW (ht.mono_left hu), ?_⟩
  intro O B
  change field T M (interior O) ≤ B ↔ _
  rw [field_le]
  refine forall_congr' fun s => ?_
  unfold stage
  have heq : UniqueCFT.Entropy.Pulse.planeNet
      (Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he).net
        (Lower.Surface.sectionAt s (interior O)) = M (Lower.Surface.sectionAt s (interior O)) :=
    g.plane (section_open s isOpen_interior)
  rw [heq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
