module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Independent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic

/-! The stabilizer package on every realizing grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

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


open Light.Symmetry (stabilizer mem_stabilizer)

theorem physical_model (hp : p ≠ 0) {V : ℝ → Motion (Hilbert hν v₀ τ)}
    (S₀ : Space G T V) (h : Speed G T)
    (S₁ : Stage N D₀ (upper hν hW τ) Ω (inversion h) Θ (scaling h) (heat S₀.clock))
    (g : Geometric D₀ (inversion h) Θ (scaling h))
    {m : Hilbert hν v₀ τ →L[ℂ] Hilbert hν v₀ τ}
    (q : Heated N D₀ (upper hν hW τ) Θ (unitRadial (inversion h) (scaling h) (heat S₀.clock)) m)
    (hm : ∀ x, m x = x ↔ x ∈ Set.range J) :
    Model N D₀ Ω (inversion h) (unitRadial (inversion h) (scaling h) (heat S₀.clock)) m J := by
  have hA := Light.Symmetry.ambient hν hS ha hl hn hu hW ht he
  have hD := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  have hf := Lower.Frame.physical r hν hS ha hl hn hu hW ht he hp
  have hd := disc_disk hν hS ha hl hn hu hW ht he
  have hr (u : stabilizer N J) (x) :
      (inversion h).act (u.val x) = u.val ((inversion h).act x) := by
    refine mirror_transport (disk_standard h one_pos) (disk_standard h one_pos)
      (hD.fixed u.property) ?_ x
    rw [← hd]
    exact (mem_stabilizer.mp u.property).2 _ Metric.isOpen_ball
  have hax := disk_axes h S₀ S₁ hd
  rw [← show (fun r => N (disc r)) = disk G from funext hd] at hax
  refine ⟨hA,hD,hf,hm,hr,stabilizer_radial S₁ hD hr,?_,?_⟩
  · intro Q hQ hQ' hc B hb X hx hx'
    exact local_commute S₁ hA hD g q hf hax hQ hQ' hc hb hx hx'
  · exact Equator.Rigid.Special.Axis.MagneticNet.independent hν hS ha hl hn hu hW ht he
      Metric.isOpen_ball (Metric.nonempty_ball.mpr one_pos) Metric.isBounded_ball

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
