module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Along
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Bound

/-! A bounded time-zero reading acts on the embedded magnetic space
by multiplication by its strong limit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer.Multiply
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Plane.Embedding (j)
open Separation.Transfer (Square)
open Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (b : ℕ → Reading) (H : Field 2 → ℝ)
    (hH : Measurable[zeroRecord] H) (hb : ∀ ω, |H ω| ≤ 1)
    (hstrong : Square ρ (fun n ξ => (b n).value (π n ξ)) (H ∘ G))

local notation "J" => j r hν hS ha hl hn hu hv ht he
local notation "realize" => Light.Plane.realize hν hv (ht.mono_left hu)
local notation "M" => Sheet.multiplier μ H hH hb

include hstrong in
/-- The lattice time-zero multiplier intertwines the realized magnetic
embedding with multiplication by the limiting field reading. -/
theorem action (x : space μ) :
    Magnetic.op V b (realize (J x)) = realize (J (M x)) :=
  action_along r hν hS ha hl hn hu hv ht he b H hH hb (hstrong.limit.mono_left hu) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
