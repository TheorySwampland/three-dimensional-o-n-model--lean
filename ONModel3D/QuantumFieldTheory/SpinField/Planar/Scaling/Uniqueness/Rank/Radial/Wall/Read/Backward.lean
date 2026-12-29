module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reader
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Assemble the full inverse radial orbit. Every positive radius uses
the same sequence and the same ultrafilter, with the original reference
value as common normalization. -/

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

open Equator.Law (dimension)
open Equator.Rigid (Growth Measured normalized_regular)
open Stress.Insertion.Radial (UnitRadius unit_one)
open Stress.Shear.Net.Window (Atom radial)

def AtRadius (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (sc : Scales Q Δ)
    (ρ K r : ℝ) (x : space Q Δ) : Prop :=
  ∀ hr : UnitRadius r,
    Reader ν hS f hu p sc ⟨r,hr.1⟩ x ∧ ‖x‖ ≤ K * (r/8)^(-ρ)

theorem inverse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (hK : 0 < K) (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    {x : space Q (dimension f Q)} (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v) :
    ∃ X : ℝ → space Q (dimension f Q),
      Stress.Insertion.Radial.Backward (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ X ∧
      X 1 = x ∧ ∀ r : ℝ, AtRadius ν hS f h.pos p sc ρ K r (X r) := by
  classical
  have he (r : ℝ) : ∃ z, AtRadius ν hS f h.pos p sc ρ K r z := by
    by_cases hr : UnitRadius r
    · obtain ⟨z,hz⟩ := reader (s := ⟨r,hr.1⟩) hν hS hf hw h hk sc hK hm hr.2
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hh => (hr hh).elim⟩
  choose X hX using he
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hp := (normalized_regular hν hS hf h.cluster (hg.unit hν hS hf h.cluster)).1.products
  have hgeom := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  refine ⟨X,⟨?_,K / (8:ℝ)^(-ρ),?_⟩,?_,hX⟩
  · intro s t hs ht
    exact Reader.flow (s := ⟨s,hs.1⟩) hν hp hgeom hs.2
      (hX t ht).1 (hX _ (hs.mul ht)).1
  · intro r hr
    refine (hX _ hr).2.trans_eq ?_
    rw [Real.div_rpow hr.1.le (by norm_num)]
    ring
  exact Reader.first hν hS h hk hp hgeom (hX 1 unit_one).1 hx hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
