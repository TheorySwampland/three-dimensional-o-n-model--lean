module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect.Bounded

/-! All compact thermal observations are generated in the algebra of
arbitrarily small rectangles. The collar and the grid use one common
temperature sequence, mesh ultrafilter and coupled realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light.Plane (nested_le)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "S₀" => Surface.Plane.realize β (nested_le U hW) (ht.mono_left hu)
local notation "M₀" => Surface.Plane.localNet β (nested_le U hW) (ht.mono_left hu)


include hS hβ he in
theorem opens_of_expands (hi : Expands r) :
    Opens S₀ M₀ t := by
  refine Opens.of_bounded ?_
  intro E K R ho hd hK hne hKE hR hER M hm X Y hX hY hmethod
  obtain ⟨g⟩ := Multiply.Grid.Parameter.exists_collar hK ho hKE
  obtain ⟨w,hw,hreg⟩ := g.exists_regular μ zero_lt_one
  have hDR := hER.mono_left ((g.nested w).2.2.2.2.trans subset_closure)
  exact Product.Grid.Parameter.compression g r hS hβ hu (nested_le U hW) ht he hi hw hreg hne ho
    (fun _ => Surface.Plane.Protect.bounded β hW (ht.mono_left hu) hd)
    hm hR hDR hX hY hmethod

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
