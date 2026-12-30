module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Region.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation

/-! The reset is supported on the aligned region consisting of the hole and its control ring. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Planar.Recovery.Plane
open Equator.Plane (data)

open Critical Filter Matrix UniqueCFT.Entropy
open Equator.Loop.Time.Light
open Equator.Plane (mem_block)
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply
open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)

variable (β : ℕ → Length.Band)

theorem reset_on (a : ℕ → Spacing) (X Z : Set ℂ) (hd : Disjoint X Z)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hv : (V : Filter Index) ≤ mesh U) (h : Sweep.Window (X ∪ Z))
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) :
    Wave.On V (Rows.patch (sites t alignedPose (X ∪ Z))) (reset β a X Z hd) := by
  let P := Rows.patch (sites t alignedPose (X ∪ Z))
  filter_upwards [Rows.fit hv (sites t alignedPose (X ∪ Z)) (fun _ => 0)] with p ⟨_, hp⟩
  have hbits : P.bits p = Law.bits a X p ∪ Law.bits a Z p := by
    rw [← Law.bits_union]
    ext k
    rw [Law.mem_bits]
    have hk := mem_aligned he h p.1 k.1
    constructor
    · intro hkp
      exact ⟨hp hkp, hk.mp (mem_block.mp hkp).1⟩
    · rintro ⟨hkt, hkp⟩
      exact mem_block.mpr ⟨hk.mpr hkp, (mem_block.mp hkt).2⟩
  change ∃ hs : P.bits p ⊆ Patch.total p,
    ∃ x : Matrix (UniqueCFT.Entropy.Pattern (P.bits p)) (UniqueCFT.Entropy.Pattern (P.bits p)) ℂ,
      (reset β a X Z hd).val p = Wave.onRegion hs x
  rw [hbits]
  exact ⟨_, _, Hole.Assembly.single_local (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p)
    (Law.bits_le a Z p) (Law.bits_disjoint a X Z p hd)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
