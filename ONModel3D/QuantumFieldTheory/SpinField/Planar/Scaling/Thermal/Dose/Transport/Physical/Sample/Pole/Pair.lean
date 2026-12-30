module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Traces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! The measured Gram identity on the chosen grid and separation
of the magnetic part by the unshifted ordered tests. -/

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

open Critical.Interaction QFTInfra.WightmanAxiom ConformalFieldTheory
open Sample.Pole (facing probe_kelvin probe_inner probe_flip)
open Equator.Quiet.Level (Corner.mirror_radius)

variable (hp : p ≠ 0) (hQ : RegularLaw μ) {n : ℕ}
local notation "M" => heat d.space.clock
local notation "Z" => d.token r hν hS ha hl hn hu hW ht he I hI hQ
local notation "D" => Sample.transmit d.stage d.heated I hI

variable {Δ : ℝ} (hd : Scales μ Δ) (hc : Conformal (Equator.Magnetic.kernel μ) Δ)

open Equator.Rigid (normalizedKernel normalizedLaw Growth)
open Equator.Quiet.Level (sample_empty sample_separates)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Stress (magneticExtension)

theorem empty_token (u : OrderedTest 0) (l : Fin 0 → Fin 2) :
    V (Z l u) = Ω := by
  rw [token_value,probe_source,pow_zero,Complex.ofReal_one,one_smul,sample_empty]
  exact Planar.Recovery.Plane.Embedding.j_vacuum r hν hS ha hl hn hu v₀ ht he

include hp in
theorem token_total (z : (F).E) (hz : z ∈ (F).magnetic)
    (h : ∀ {m : ℕ} (k : Fin m → Fin 2) (v : OrderedTest m), ⟪z,Z k v⟫_ℝ = 0) :
    z = 0 := by
  have hμ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨_,_,hM,_⟩ := Equator.Magnetic.reconstructs hν hS hp hμ
  obtain ⟨B⟩ := Axis.Probe.traces hν hS hp hμ hM.1
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hgain : 0 < gain μ := inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hp hμ))
  rw [value_magnetic,d.range] at hz
  obtain ⟨x,hx⟩ := hz
  have hv : x = 0 := by
    apply sample_separates hν hS ha hl hn hp hμ B
    intro m k v
    have he' : ⟪V z,V (Z k v)⟫_ℂ = 0 :=
      Complex.ext (by rw [← value_inner]; exact h k v) (inner_fixed (value_real d.heated I hI _) (value_real d.heated I hI _))
    rw [token_value,probe_source,map_smul,map_smul,← hx,inner_smul_right,(J).inner_map_map] at he'
    exact (mul_eq_zero.mp he').resolve_left (Complex.ofReal_ne_zero.mpr (pow_ne_zero m hgain.ne'))
  rw [hv,map_zero] at hx
  apply value_injective d.heated I hI
  rw [← zero_smul ℝ z,value_smul,Complex.ofReal_zero,zero_smul,← hx]

include hp hd hc in
theorem token_gram {m : ℕ} (hK : (magneticExtension (normalizedKernel μ)).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (u : OrderedTest n) (k : Fin m → Fin 2) (v : OrderedTest m) :
    ⟪Stress.Multiple.Expansion.Window.window (magneticExtension (normalizedKernel μ)) Δ l (Sample.Pole.image Δ u),
      Stress.Multiple.Expansion.Window.window (magneticExtension (normalizedKernel μ)) Δ k (Sample.Pole.image Δ v)⟫_ℝ =
      ⟪(D).adjoint (Z l u),(D).adjoint (Z k v)⟫_ℝ := by
  have hμ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hh := (Equator.Rigid.Special.Interior.system hν hS hp hμ hd hc).covariance
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hm := (Equator.Rigid.normalized_regular hν hS hp hμ (hg.unit hν hS hp hμ)).1.products
  have hk := hg.normalized_moments hν hS hp hμ hd
  have hf (i) := (forward u i).front Δ
  have hg' (i) := (forward v i).front Δ
  have hshift := Equator.Quiet.Sphere.translated_inner hν hS ha hl hn
    (probe_future hQ l (facing Δ ∘ Sample.Pole.source u) hf) (probe_future hQ k (facing Δ ∘ Sample.Pole.source v) hg')
    (v := Pi.single 0 1) (by simp)
  rw [probe_flip,probe_move] at hshift
  rw [Sample.Pole.gram hh hm hk hK,Sample.transmit_gram,
    d.token_flip r hν hS ha hl hn hu hW ht he I hI hp hQ hd hc,
    d.token_flip r hν hS ha hl hn hu hW ht he I hI hp hQ hd hc,
    heat_time hν hS ha hl hn hu hW ht he d.space zero_le_one,
    j_heat_inner r hν hS ha hl hn hu v₀ ht he one_pos,hshift,probe_inner]

include hp hd hc in
theorem token_step (l : Fin n → Fin 2) (u : OrderedTest n) :
    (F).heat ((D).adjoint (Z l u)) =
      (D).adjoint (Z l (Sample.Pole.move Δ ⟨Real.exp (-1),unit_mem.1⟩ unit_mem.2.le u)) := by
  apply Sample.transmit_step
  rw [token_value,token_value]
  exact (d.probe_affine r hν hS ha hl hn hu hW ht he hp hQ hd hc
    (s := ⟨Real.exp (-1),unit_mem.1⟩) unit_mem.2 l u).symm

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end
