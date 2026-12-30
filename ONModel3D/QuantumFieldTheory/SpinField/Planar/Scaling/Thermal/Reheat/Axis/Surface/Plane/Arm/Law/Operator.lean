module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator

/-! The support test for the moving vacuum suffices to place a
diagonal reading outside an open window in the commutant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law

open Critical Filter Set
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (nested nested_le)
open UniqueCFT.Entropy
open Equator.Plane (mem_block)
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane.Hole.Assembly (agree)
open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)
open Light.Recover (pullback Localized)

export Planar.Recovery.Plane.Arm.Law (row_commute)

variable (β : ℕ → Length.Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {a : ℕ → Spacing} (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW

def Supported : Prop :=
  ∀ {D : Set ℂ} {P : Patch}, IsOpen D → Sweep.Window D →
    (∀ᶠ p in V, P.bits p ⊆ Patch.total p) →
    (∀ᶠ p : Index in V, Lower.Contact.test t (fun _ => (1,0)) D p.1 p.2.1 ⊆ P p.1 p.2.1) →
      Localized V (realize β v₀ ht) P (localNet β v₀ ht D)

set_option maxHeartbeats 800000 in
include he in
theorem remote (hl : Supported β hW ht) {Y : Set ℂ} (hY : IsOpen Y) (hb : Bornology.IsBounded Y)
    (f : FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (ho : Outside V a Y f) :
    pullback (realize β v₀ ht) (op V f hf) ∈ (localNet β v₀ ht Y).commutant := by
  let Q := Rows.patch (sites t alignedPose Y)
  have hQ := Rows.patch_fit v₀ (sites t alignedPose Y)
  have hy : Sweep.Window Y := ⟨hY.measurableSet,hb⟩
  have hloc := hl (P := Q) hY hy hQ
    (.of_forall fun _ => Finset.Subset.refl _)
  apply hloc (seq f hf)
  unfold Light.Recover.Remote
  filter_upwards [ho] with p hp hs X
  refine row_commute f p hs (fun x y hxy => hp x y ?_) X
  refine agree.mpr fun k hk => agree.mp hxy k ?_
  intro h
  exact hk ((mem_bits a Y p k.val).mpr
    ⟨hs h, (mem_aligned he hy p.1 k.val.1).mp (mem_block.mp h).1⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
