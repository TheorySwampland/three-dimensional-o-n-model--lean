module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Implement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariant

/-! Physical interior locality for commutants of the concentric disks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Axis.Purity.Insert (Grid Column germ)
open Axis.Probe (Letter Traces)
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j j_heat j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π Y (Element.sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "v₀" => nested_le U hW
local notation "Ω" => origin hν v₀ g.tends
local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale
local notation "G₀" => Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)
local notation "κ" => (fun a : ℝ => Light.Plane.time hν v₀ g.tends ((a:ℂ)*Complex.I))

open Critical.Interaction
open Axis.Dilation (Space Speed)
open Axis.Purity.Insert (germ_local germ_real germ_conserved)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)

local notation "H" => Hilbert hν v₀ g.tends
local notation "T₀" => translation hν hW g.tends

local notation "N" => localNet hν v₀ g.tends

set_option maxHeartbeats 900000 in
theorem disk (X : Column g)
    {V : ℝ → Motion H} (hV : Space G₀ T₀ V)
    {b : ℝ} (hb : 0 < b) {A : H →L[ℂ] H}
    (hA : A ∈ smooth (time R₀) ((G₀).net.alg (near b)).commutant)
    {z v : H} (hz : z ∈ orbit (time R₀)) (hv : v ∈ orbit (time R₀))
    (k : Fin 3) (x : ℝ × ℂ) (hx : ‖x.2‖ ≤ b/4) (ht : |x.1| ≤ b/16) :
    current (germ hW X) z A v k x = 0 := by
  have hplane (D : Set ℂ) (ho : IsOpen D) :
      UniqueCFT.Entropy.Pulse.planeNet (G₀).net D = N D :=
    (Axis.Trace.actual_grid hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale).plane ho
  exact interior (germ hW X) (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hV hplane
    (Planar.Recovery.Plane.Physical.generation hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale).generated
    (Planar.Recovery.Plane.Physical.outer hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (germ_local hW X) (germ_real hW X) hz hv hA hb k ⟨by linarith,by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
