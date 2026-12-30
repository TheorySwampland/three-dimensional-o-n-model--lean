module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge.Line

/-! A limiting scalar forecast in the magnetic sector is orthogonal
to the vacuum and has invariant coefficients on the ordered probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ


open Equator.Rigid.Special.Axis.Dilation (Dilates dilation)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)

open Equator.Quiet.Level.Disk
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (shiftWord)
open Planar.Recovery.Plane (project futureSpace mirror_preserving stationary common)
open Planar.Recovery.Plane.Embedding (j_heat j_heat_inner pull translation)
open FirstZero (RegularLaw)
open Sample.Pole (probe probe_source source probe_move probe_future word_advance forward)
open scoped InnerProductSpace ComplexConjugate

namespace Surface

variable (d : Surface r hν hS ha hl hn hu hW ht he)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))

local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "K" => unitRadial (inversion d.speed) (scaling d.speed) (heat d.space.clock)
local notation "L" => motion d.stage d.heated I hI

variable (hp : p ≠ 0) (hQ : RegularLaw μ) {n : ℕ}
local notation "M" => heat d.space.clock

open Thermal.Exclusion.Detection.Mixing (borel)
open Sample (Strong transmit exchange)
open Sample.Observed (restore Follows)
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Embedding (lattice j_vacuum)
open Uniqueness.Rank.Radial.Spin (Color)

local notation "A" => Axis.Purity.frame hν hW τ (realizes hν hu hW ht d.heated I hI)
local notation "Z" => d.token r hν hS ha hl hn hu hW ht he I hI hQ
local notation "D" => transmit d.stage d.heated I hI

theorem follows {Y : ℕ → Thermal.Exclusion.Detection.Positive.Cross.Space}
    {x : (F).E} {y : Planar.Recovery.Plane.space μ} (hy : V x = J y) (hY : Strong A Y x) :
    Follows ν μ U π X ρ (fun i => restore hν (Y i)) (Sample.Observed.re μ.toMeasure y.val) := by
  have hm : Tendsto (fun i => dist (Axis.Purity.carry hν ((lattice r y).val i))
      ((A).lift i x)) U (𝓝 0) := by
    simp only [Axis.Purity.frame_lift,hy]
    exact Axis.Purity.reading_close hν τ
      (Axis.MagneticNet.j_whole r hν hS ha hl hn hu hW ht he y)
  refine Sample.Observed.transfer hu hν r hS ha hl hn ?_
  have hs := hm.add (show Tendsto (fun i => dist (Y i) ((A).lift i x)) U (𝓝 0) from hY)
  rw [zero_add] at hs
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun i => dist_triangle_right _ _ ((A).lift i x)) hs

abbrev Words := Σ m : ℕ, OrderedTest m

def tokens (i : Σ w : Words, Color w.1) : (F).E := Z i.2 i.1.2

theorem scalar {x ω : (F).E} (hm : x ∈ (F).magnetic) (hω : V ω = Ω)
    {Y : ℕ → Stress.Fixed.Observable} {b k : ℕ → ℕ}
    (htest : ∀ i, Dose.Scalar.Test ν (b i) (Y i))
    (hs : Strong A (fun i => borel (k i) (exchange (Y i))) x) :
    Sample.Bridge.ScalarOn (P := F) (m := fun w : Words => w.1)
      (d.tokens r hν hS ha hl hn hu hW ht he I hI hQ) ω x := by
  rw [value_magnetic,d.range] at hm
  obtain ⟨v,hv⟩ := hm
  have hh := d.follows r hν hS ha hl hn hu hW ht he I hI hv.symm hs
  have hy (i) := Sample.Observed.scalar hν (htest i) (k i)
  constructor
  · rw [value_inner,← hv,hω,← j_vacuum r hν hS ha hl hn hu v₀ ht he,
      (J).inner_map_map,Sample.Observed.vacuum_inner]
    exact Follows.center hu r hh hy
  rintro ⟨m,u⟩
  have h (l : Color m) : ⟪x,Z l u⟫_ℝ =
      ∫ ω, Sample.Observed.re μ.toMeasure v.val ω * (Sample.Pole.row μ l (Sample.Pole.source u)).apply ω
        ∂μ.toMeasure := by
    rw [value_inner,← hv,token_value,(J).inner_map_map,Sample.Observed.observed_inner]
  change Uniqueness.Rank.Radial.Spin.Invariant (fun l : Color m => ⟪x,Z l u⟫_ℝ)
  simp_rw [h]
  exact Follows.spin hu hν r hS hQ hh hy (fun i => (forward u i).compact)

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end
