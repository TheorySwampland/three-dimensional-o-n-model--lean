module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bridge.Reference
import Mathlib.Tactic.Linarith

/-! A concrete realization of both skew values at the same physical
disk. All readings used by the estimate are built in this law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Bridge

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology Real
open Critical.Interaction NonGaussian
open Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization mirror_preserving future)
open Planar.Recovery.Plane.Embedding (j)
open Sphere (calibrate)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open MirrorCap.Shift (dimension)
open Radial (Regular)
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {x : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ T κ b m s ε C q L : ℝ}
    (r : Realization ρ ν.toMeasure Q x X (fun n => Planar.Recovery.Strong.Mesh.field S
      (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hw : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hw ht he
local notation "J" => j r hν hS ha hl hn hu (nested_le U hw) ht he
local notation "u₀" => And.left (And.right (calibrate hν hS hp hQ hd))

include hc in
theorem physical (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G) (hC : Corner.Circles G)
    (h : Collar.Setup u₀ κ b T m s ε C q L) :
    Realized u₀ κ T s (fun c => skew u₀ G J T (bridge (3-Δ) c s)) := by
  intro c hcos
  exact Split.physical r hν hS ha hl hn hu hw ht he hp hQ hd hc K hD hY hC h.large h.source
    (Radial.regular_bridge (hcos.trans_lt h.angle) _ _)
    (Collar.bound (bridge_bound h.degree.le h.angle hcos _) h.angle h.source.le)
    (Collar.bound (reverse_bound h.degree.le h.angle hcos _) h.angle h.source.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Bridge
end
