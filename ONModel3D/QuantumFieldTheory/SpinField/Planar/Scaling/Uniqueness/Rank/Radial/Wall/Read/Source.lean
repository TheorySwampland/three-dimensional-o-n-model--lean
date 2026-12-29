module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The inverse orbit determined by the actual heat direction is neutral.
Testing the original normalized reading against the replica cone then
supplies the physical source, including the mixed endpoint insertion. -/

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

open Thermal.Infrared
open Thermal.Infrared.Correlation (tick tick_unit)
open Equator.Rigid (Measured Growth normalized_regular)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Thermal.Dose.Leg (Geometry)

def form (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (j i : ℕ) : Test →ₗ[ℝ] ℝ :=
  measure ν hS f Q (dimension f Q) (clock j) (hu i)

def Leg (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    Prop :=
  Expansion.Leg g (candidate f Q) (vectorize Q (dimension f Q)) (form ν hS f Q hu)

variable {g : Geometry (normalizedKernel Q) (dimension f Q)} {x : space Q (dimension f Q)}

theorem source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v)
    (hl : Leg ν hS f Q h.pos g) :
    ∃ X : ℕ → space Q (dimension f Q), Wedge.Source g (candidate f Q) ρ x ρ tick X := by
  have hs := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨X,hX,hR⟩ := dyadic hν hS hf hw h hk hs hK hm hx hv
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hp := (normalized_regular hν hS hf h.cluster (hg.unit hν hS hf h.cluster)).1.products
  refine ⟨X,source_of_readings hl hk ?_ hX ?_⟩
  · intro j
    exact (hR j).measures hν hS hf h hk hp hm (tick_unit j).2
  intro j
  exact neutral hν hS hf hw h ((hR j).test hν hS hf h hk hp hm (tick_unit j).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
