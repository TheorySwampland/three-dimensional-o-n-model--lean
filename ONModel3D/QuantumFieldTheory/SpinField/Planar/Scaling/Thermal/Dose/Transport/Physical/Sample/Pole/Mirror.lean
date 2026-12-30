module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge.Adjoint

/-! On the magnetic sector of the full physical space, the unit
inversion acts by Kelvin transport with the real structure removed. -/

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

include hp hd hc

theorem probe_mirror (x : Planar.Recovery.Plane.space μ) :
    (inversion d.speed).act ((Θ).act (J x)) =
      J ((kelvinChange (Equator.Rigid.Special.Interior.system hν hS hp
        (show μ ∈ clusterLaws ν S p from ⟨a,ha,hl⟩) hd hc).covariance (common hν hS ha hl hn)).act x) := by
  have hh := (Equator.Rigid.Special.Interior.system hν hS hp
    (show μ ∈ clusterLaws ν S p from ⟨a,ha,hl⟩) hd hc).covariance
  have H := physical_radius r hν hS ha hl hn hu hW ht he hp hd hh d.kinematics d.disks d.rays one_pos x
  have heq : (scale_keeps hd one_pos).symm.act x = x := by
    rw [← scale_one hd ((scale_keeps hd one_pos).symm.act x),(scale_keeps hd one_pos).act_symm x]
  rw [Equator.Quiet.Level.Corner.mirror_radius d.space d.speed one_pos,Real.log_one,mul_zero,(scaling d.speed).zero,
    Path.atRadius_apply,scale_one hd,heq] at H
  exact H

theorem transmit_magnetic (x : (F).E) (hx : x ∈ (F).magnetic) : D x ∈ (F).magnetic := by
  have ht' {s : ℝ} (hs : 0 < s) {z} (hz : z ∈ Set.range J) : M s z ∈ Set.range J := by
    obtain ⟨y,rfl⟩ := hz
    rw [heat_time hν hS ha hl hn hu hW ht he d.space hs.le,
      j_heat r hν hS ha hl hn hu v₀ ht he hs]
    exact Set.mem_range_self _
  have hi {z} (hz : z ∈ Set.range J) : (inversion d.speed).act z ∈ Set.range J := by
    obtain ⟨y,rfl⟩ := hz
    have hh := d.probe_mirror r hν hS ha hl hn hu hW ht he hp hd hc ((Path.recordStar μ).act y)
    rw [← Path.j_star r hν hS ha hl hn hu v₀ ht he,(Θ).twice] at hh
    exact ⟨_,hh.symm⟩
  rw [value_magnetic,d.range] at hx ⊢
  rw [Sample.transmit_apply,Conjugation.push_apply]
  apply ht' (by norm_num)
  obtain ⟨y,hy⟩ := hi (ht' one_pos (hi hx))
  rw [← hy,physical_scaling r hν hS ha hl hn hu hW ht he hp hd hc d.kinematics d.disks d.rays
    d.space d.speed (by norm_num : (0:ℝ) < 2)]
  exact Set.mem_range_self _

theorem token_flip (l : Fin n → Fin 2) (u : OrderedTest n) :
    (inversion d.speed).act (M 9 (V (Z l u))) = J (project μ (probe hQ l (facing Δ ∘ Sample.Pole.source u))) := by
  have hh := (Equator.Rigid.Special.Interior.system hν hS hp
    (show μ ∈ clusterLaws ν S p from ⟨a,ha,hl⟩) hd hc).covariance
  have hs : (0:ℝ) < 9 := by norm_num
  rw [token_value,d.probe_heat r hν hS ha hl hn hu hW ht he hQ hs,
    ← probe_real r hν hS ha hl hn hu hW ht he hQ l (shiftWord hs.le u),
    d.probe_mirror r hν hS ha hl hn hu hW ht he hp hd hc,
    probe_kelvin hQ l hh (common hν hS ha hl hn)]

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end
