module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Eliminate

/-! The packet elimination on a realizing grid, with only the
magnetic cutoff and terminal system still to supply. -/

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

open Stress.Shear.Net.Window (empty empty_radial empty_valid radial_eq)
open Thermal.Exclusion.Delete.Exterior (System)
open Uniqueness (Realizes)
open Thermal.Dose.Mirror (Packet pairing bond)
open Thermal.Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured normalizedKernel)
open Selection.Threshold (band)

variable {u : ℕ → ℕ} (hr : Realizes ν S p u μ) (hw : Measured ν S p)

local notation "δ" => dimension p μ
local notation "e" => candidate p μ

include hp hr hw

theorem line {x y ω : (F).E} (hω : V ω = Ω)
    (hx : x ∈ band (F).heat e) (hy : y ∈ band (F).heat e)
    (hm : D x ∈ (F).magnetic) (hm' : D y ∈ (F).magnetic)
    (hs : Sample.Bridge.ScalarOn (P := F) (m := fun w : Words => w.1)
      (d.tokens r hν hS ha hl hn hu hW ht he I hI hQ) ω (D x))
    (hs' : Sample.Bridge.ScalarOn (P := F) (m := fun w : Words => w.1)
      (d.tokens r hν hS ha hl hn hu hW ht he I hI hQ) ω (D y))
    (hy' : D y ≠ 0) : ∃ c : ℝ, D x = c • D y := by
  obtain ⟨_,hd,hc⟩ := hw.primary hν hS hp hr.cluster
  have hg := (Thermal.Dose.Sphere.Scale.measured hν hS hp hw hr.cluster).1
  refine Sample.Bridge.collinear (P := F) (I := Words) (m := fun w => w.1)
    (f := fun w => Sample.Pole.image δ w.2) («D» := D)
    hν hS hp hw hr (fun w => Sample.Pole.valid δ w.2) ?_ ?_ ?_ ?_ hx hy hm hm' hs hs' hy'
  · let b : OrderedTest 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    refine ⟨⟨⟨0,b⟩,Fin.elim0⟩,?_,?_⟩
    · exact value_injective d.heated I hI ((d.empty_token r hν hS ha hl hn hu hW ht he I hI hQ b
        Fin.elim0).trans hω.symm)
    · change Stress.Multiple.Expansion.Window.window (Stress.magneticExtension (normalizedKernel μ)) δ (Fin.elim0 : Fin 0 → Fin 2)
        (Sample.Pole.image δ b) = _
      have he' : Sample.Pole.image δ b = empty.f := Subsingleton.elim _ _
      rw [he']
      have hz := empty_radial hg.conformal
      rw [radial_eq hg.conformal empty_valid] at hz
      exact hz
  · intro z hz hh
    exact d.token_total r hν hS ha hl hn hu hW ht he I hI hp hQ z hz fun {n} l v =>
      hh ⟨⟨n,v⟩,l⟩
  · rintro ⟨⟨n,v⟩,l⟩ ⟨⟨m,w⟩,k⟩
    exact d.token_gram r hν hS ha hl hn hu hW ht he I hI hp hQ hd hc hg.conformal l v k w
  rintro ⟨⟨n,v⟩,l⟩
  let q : Spacing := ⟨Real.exp (-1),unit_mem.1⟩
  exact ⟨⟨⟨n,Sample.Pole.move δ q unit_mem.2.le v⟩,l⟩,
    d.token_step r hν hS ha hl hn hu hW ht he I hI hp hQ hd hc l v,
    Sample.Pole.step hg.conformal hg.bounded q unit_mem.2.le l v⟩

theorem vanish {b : ℕ → ℕ} {k : ℕ} {B : ℝ}
    (hN : Tendsto (fun i => (u i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (hs : System A L u k B) (hc : band (F).heat e ≤ (F).magnetic)
    (hscale : Thermal.Unit.Scale ν u e)
    {Y : ℕ → Stress.Fixed.Observable}
    (hY : ∀ α > (0:ℝ), Packet ν (e+α) u b Y)
    (hZ : ∀ α > (0:ℝ), Packet ν (e+α) u b (fun i => bond ν (u i)))
    (hz : ∀ i, Dose.Scalar.meter ν (u i) (Y i) = 0) :
    MapClusterPt 0 atTop (fun i => pairing ν (u i) (Y i) (Y i)) := by
  obtain ⟨_,hd,hK⟩ := hw.primary hν hS hp hr.cluster
  have hreg := FirstZero.cluster_regular hν hS hp hr.cluster
  obtain ⟨x,hx,hx'⟩ := d.capture r hν hS ha hl hn hu hW ht he I hI hN hs hY
  obtain ⟨y,hy,hy'⟩ := d.capture r hν hS ha hl hn hu hW ht he I hI hN hs hZ
  obtain ⟨ω,hω⟩ := d.vacuum r hν hS ha hl hn hu hW ht he I hI
  have hm := d.transmit_magnetic r hν hS ha hl hn hu hW ht he I hI hp hd hK x (hc hx)
  have hm' := d.transmit_magnetic r hν hS ha hl hn hu hW ht he I hI hp hd hK y (hc hy)
  refine Sample.vanish hν hu hscale hz (hY 1 one_pos) (hZ 1 one_pos) hx' hy' ?_
  exact d.line r hν hS ha hl hn hu hW ht he I hI hp hreg hr hw hω hx hy hm hm'
    (d.scalar r hν hS ha hl hn hu hW ht he I hI hreg hm hω (hY 1 one_pos).test hx')
    (d.scalar r hν hS ha hl hn hu hW ht he I hI hreg hm' hω (hZ 1 one_pos).test hy')

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end
