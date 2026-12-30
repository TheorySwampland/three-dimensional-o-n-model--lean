module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale
import Mathlib.Tactic.Linarith

/-! Ordered magnetic probes in the real fiber. A forward shift is
the physical time heat, and dilation is the change of length unit. -/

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

theorem probe_real (l : Fin n → Fin 2) (u : OrderedTest n) :
    (Θ).act (J (project μ (probe hQ l (Sample.Pole.source u)))) = J (project μ (probe hQ l (Sample.Pole.source u))) := by
  have h := Path.real_words r hν hS ha hl hn hu v₀ ht he hQ l u
  rw [probe_source,map_smul,map_smul,map_smulₛₗ,Complex.conj_ofReal,h]

def token (l : Fin n → Fin 2) (u : OrderedTest n) : (F).E :=
  (value_onto d.heated I hI (probe_real r hν hS ha hl hn hu hW ht he hQ l u)).choose

theorem token_value (l : Fin n → Fin 2) (u : OrderedTest n) :
    V (d.token r hν hS ha hl hn hu hW ht he I hI hQ l u) =
      J (project μ (probe hQ l (Sample.Pole.source u))) :=
  (value_onto d.heated I hI (probe_real r hν hS ha hl hn hu hW ht he hQ l u)).choose_spec

include hn in
theorem probe_translation {s : ℝ} (hs : 0 < s) (l : Fin n → Fin 2) (u : OrderedTest n) :
    translation hν hS ha hl (Pi.single 0 s) (project μ (probe hQ l (Sample.Pole.source u))) =
    project μ (probe hQ l (Sample.Pole.source (shiftWord hs.le u))) := by
  have hx := probe_future hQ l _ (forward u)
  have hx' := probe_future hQ l _ (forward (shiftWord hs.le u))
  have he' := probe_move hQ l (Sample.Pole.source u) (stationary hν hS ha hl (Pi.single 0 s))
  have hg : Sample.Pole.source (shiftWord hs.le u) = Sample.Pole.advance s ∘ Sample.Pole.source u :=
    funext fun i => word_advance _ _ _
  rw [← hg] at he'
  refine ext_inner_left ℂ fun y => ?_
  have hy := Planar.Recovery.Plane.supported hν hS ha hl hn y.property
  have ht' := Equator.Quiet.Sphere.translated_inner hν hS ha hl hn hy hx (v := Pi.single 0 s)
    (by simpa using hs.le)
  have hp' : project μ y.val = y := Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.property)
  rw [hp',he'] at ht'
  have hr := Planar.Recovery.Plane.reflected_complex hν hS ha hl hn hy hx'
  rw [hp'] at hr
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y _).trans (ht'.trans hr)

theorem probe_heat {s : ℝ} (hs : 0 < s) (l : Fin n → Fin 2) (u : OrderedTest n) :
    M s (J (project μ (probe hQ l (Sample.Pole.source u)))) =
      J (project μ (probe hQ l (Sample.Pole.source (shiftWord hs.le u)))) := by
  rw [heat_time hν hS ha hl hn hu hW ht he d.space hs.le,
    j_heat r hν hS ha hl hn hu v₀ ht he hs,probe_translation hν hS ha hl hn hQ hs]

open Critical.Interaction QFTInfra.WightmanAxiom ConformalFieldTheory

variable {Δ : ℝ} (hd : Scales μ Δ) (hc : Conformal (Equator.Magnetic.kernel μ) Δ)

include hp hd hc

theorem probe_scale {s : ℝ} (hs : 0 < s) (l : Fin n → Fin 2) (u : OrderedTest n) :
    scaling d.speed (Real.log s) (J (project μ (probe hQ l (Sample.Pole.source u)))) =
      J (project μ (probe hQ l (Sample.Pole.source (Chart.dilate Δ hs u)))) := by
  rw [physical_scaling r hν hS ha hl hn hu hW ht he hp hd hc d.kinematics d.disks d.rays
    d.space d.speed hs,probe_source,probe_source,map_smul,map_smul,map_smul,Path.project_scale hQ hd hs,map_smul,map_smul]

theorem probe_affine {s : Spacing} (hs : s.val < 1) (l : Fin n → Fin 2) (u : OrderedTest n) :
    scaling d.speed (-Real.log s.val) (M (10-10*s.val) (J (project μ (probe hQ l (Sample.Pole.source u))))) =
      J (project μ (probe hQ l (Sample.Pole.source (Sample.Pole.move Δ s hs.le u)))) := by
  rw [← Real.log_inv,d.probe_heat r hν hS ha hl hn hu hW ht he hQ
    (show 0 < 10-10*s.val by linarith),
    d.probe_scale r hν hS ha hl hn hu hW ht he hp hQ hd hc (inv_pos.mpr s.property)]
  rfl

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end
