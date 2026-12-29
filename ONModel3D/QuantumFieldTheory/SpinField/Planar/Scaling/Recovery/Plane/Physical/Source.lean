module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Approximation

/-! The moving-window source of a magnetic limit from its rigid motion and time filter. -/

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
open Lower.Splitting (Product rep)
open Cone.Physical (translation_vacuum translation_time spatial zero_energy)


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

local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)

variable (hf : Lower.Duality.FilterEstimate hν)
include hf

open UniqueCFT.Modular.Inclusion (Kinematics)

theorem approximable (E : Set ℂ) (ho : IsOpen E) (hb : Bornology.IsBounded E) :
    PulseWord.Algebra.Approximable (N E) := by
  let : TopologicalSpace.SeparableSpace H := separable hν hS ha hl hn hu hW ht he hf
  exact Lower.Surface.window_approximable
      (generation hν hS ha hl hn hu hW ht he)
      (Lower.Duality.exterior_test hν hW (ht.mono_left hu) hf.exterior)
      (cyclic hν hS ha hl hn hu hW ht he hf)
      (Lower.Surface.speed hν hW (ht.mono_left hu))
      (spatial hν hW (ht.mono_left hu))
      (translation_vacuum hν hW (ht.mono_left hu))
      (translation_time hν hW (ht.mono_left hu))
      (zero_energy hν hW (ht.mono_left hu)) E ho hb

def source (K : Kinematics (ground hν hS ha hl hn hu hW ht he hf))
    (hr : Sweep.PlanarRigid Ω N) :
    Lower.Source (ground hν hS ha hl hn hu hW ht he hf) t (nested U W) := by
  letI : TopologicalSpace.SeparableSpace H := separable hν hS ha hl hn hu hW ht he hf
  exact Lower.Surface.physical_source
      (generation hν hS ha hl hn hu hW ht he)
      (Lower.Duality.exterior_test hν hW (ht.mono_left hu) hf.exterior)
      (cyclic hν hS ha hl hn hu hW ht he hf)
      (Lower.Surface.speed hν hW (ht.mono_left hu))
      (spatial hν hW (ht.mono_left hu))
      (translation_vacuum hν hW (ht.mono_left hu))
      (translation_time hν hW (ht.mono_left hu))
      (zero_energy hν hW (ht.mono_left hu))
      (Lower.Symmetry.Flip.reflection hν hW (ht.mono_left hu)) K hr
      (enlargement hν hS ha hl hn hu hW ht he hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Physical
end
