module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Enlarge an aligned patch along a regular collar parameter. Interior
recovery and the buffered exterior limit transport the exact thermal
record on that patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Critical Filter MeasureTheory Metric Set Bornology UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply (alignedPose sampledInformation_aligned)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Recovery.Cell (information information_le)
open Recovery.Plane.Contact (sampledInformation planePosition collarRegion collarOuter
  collarOuter_window collarOuter_isOpen exceptional exists_rectangular_parameter
  collarRegion_buffer collarOuter_monotone)
open Recovery.Plane.Footprint (J)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {t : ℕ → ℝ}

theorem aligned_transport (r : Realization ρ β μ π g
    (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Opening.Expands r) (hc : Guard.Corner)
    {U V : Set ℂ} (hoU : IsOpen U) (hbU : IsBounded U) (hUV : Disjoint (closure U) (closure V)) :
    ∃ P X : Set ℂ, IsOpen P ∧ Sweep.Window P ∧ closure U ⊆ P ∧ IsOpen X ∧
      Sweep.Window X ∧ closure P ⊆ X ∧ Disjoint X V ∧
      ∃ J₀, Opening.Transports ρ β μ π g (fun i => seen ↑(sites t alignedPose P i)) J₀ := by
  obtain ⟨d,hd,hsep⟩ := hUV.exists_cthickenings hbU.isCompact_closure isClosed_closure
  let X := thickening d (closure U)
  have hX : IsOpen X := isOpen_thickening
  have hXW : Sweep.Window X := ⟨hX.measurableSet,hbU.closure.thickening⟩
  have hXV : Disjoint X V := hsep.mono (thickening_subset_cthickening _ _)
    (subset_closure.trans (self_subset_cthickening _))
  have hEmpty : Sweep.Window (∅ : Set ℂ) := ⟨MeasurableSet.empty,isBounded_empty⟩
  obtain ⟨A,B,u,v,s,hu,hv,_,hUin,_,hUP,_,hPX,_,_,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    exists_rectangular_parameter μ (A := U) (B := ∅) (X := X) (Y := ∅)
      ⟨hoU.measurableSet,hbU⟩ hEmpty hX isOpen_empty (self_subset_thickening hd _)
      (by simp) (by simp)
  let P := collarOuter A u s
  have hP : Sweep.Window P := collarOuter_window A u s
  have htP : Opening.Transports ρ β μ π g (fun i => sampledInformation (a i) P) (J μ P) := by
    refine Opening.transport r hS h (E := collarOuter A u)
      (fun _ => information_le _) (show s ∉ exceptional μ (collarOuter A u) from h₀)
      (fun w _ => collarOuter_isOpen A u w) ?_ ?_
    · intro w hw c δ hδ hsub
      exact Opening.interior r hi (collarOuter_isOpen A u s) c δ hδ
        (hsub.trans (collarOuter_monotone A hu.le hw.le))
    intro w hw
    obtain ⟨e,he',hbuf⟩ := collarRegion_buffer A B hu hv hw
    exact Opening.Exterior.limit r hS h (Opening.plane r hS h hc) hc
      (Guard.slit_of_twist Current.bounded_twist) he' (collarOuter_isOpen A u w)
      (show thickening e P ⊆ collarOuter A u w from hbuf 0)
  refine ⟨P,X,collarOuter_isOpen A u s,hP,hUin.trans (subset_closure.trans hUP),
    hX,hXW,hPX,hXV,J μ P,?_⟩
  have heq : (fun i => sampledInformation (a i) P) = fun i => seen ↑(sites t alignedPose P i) :=
    funext (sampledInformation_aligned he hP)
  rw [← heq]
  exact htP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
