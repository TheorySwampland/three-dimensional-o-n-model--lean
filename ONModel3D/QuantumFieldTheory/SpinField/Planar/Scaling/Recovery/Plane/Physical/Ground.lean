module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Generation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Result

/-! Cyclic windows and the physical ground of every nonzero magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open scoped Topology

open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open Cone.Physical (translation_vacuum)

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)

include hS ha hl hn he

theorem cyclic (D : Set ℂ) (hd : IsOpen D) (hD : D.Nonempty) : Cyclic (N D) Ω :=
  Protect.cyclic hν hW (ht.mono_left hu)
    (generation hν hS ha hl hn hu hW ht he)
    (Lower.Duality.room_actual hν hW (ht.mono_left hu) hd hD)

theorem outer : Notch.Outer N :=
  Lower.Surface.outer (generation hν hS ha hl hn hu hW ht he)
    (Lower.Duality.exterior_actual hν hW (ht.mono_left hu))
    (cyclic hν hS ha hl hn hu hW ht he)

def ground : Ground (Hilbert hν (nested_le U hW) (ht.mono_left hu)) :=
  Lower.Surface.openGround <|
    Lower.Surface.ground (Lower.Surface.speed hν hW (ht.mono_left hu))
      (generation hν hS ha hl hn hu hW ht he).generated
      (translation_vacuum hν hW (ht.mono_left hu))
      (cyclic hν hS ha hl hn hu hW ht he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical
end
