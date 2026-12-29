module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey

/-! Spacetime translations preserve the real Gevrey test class and
carry supports to the translated regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom MeasureTheory
open Margin (wedgeCoordinates)
open Projection (Inside)
open Projection.Gevrey (timeJet windows)
open Projection.Entire (Letter)
open UniqueCFT.Geometry
open UniqueCFT.Diamond (time)

def shiftRealTest (a : Wedge.Point) (f : RealTest) : RealTest :=
  f.compSubConstCLM ℝ (wedgeCoordinates.symm a)

theorem shiftRealTest_apply (a : Wedge.Point) (f : RealTest) (x : Point 2) :
    shiftRealTest a f x = f (x - wedgeCoordinates.symm a) := rfl

theorem shiftRealTest_complexify (a : Wedge.Point) (f : RealTest) :
    shiftTest a (JointField.complexify f) = JointField.complexify (shiftRealTest a f) :=
  SchwartzMap.ext fun _ => rfl

private theorem timeJet_sub (n : ℕ) (f : Point 2 → ℝ) (v : Point 2) :
    timeJet n (fun x => f (x-v)) = fun x => timeJet n f (x-v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    change fderiv ℝ (timeJet n (fun x => f (x-v))) x time = fderiv ℝ (timeJet n f) (x-v) time
    rw [ih, fderiv_comp_sub]

theorem shiftRealTest_gevrey {q : ℝ} (a : Wedge.Point) {f : RealTest} (hf : f ∈ windows q) :
    shiftRealTest a f ∈ windows q := by
  obtain ⟨hc, C, hC, hb⟩ := hf
  refine ⟨hc.comp_homeomorph (Homeomorph.subRight (wedgeCoordinates.symm a)), C, hC, fun n => ?_⟩
  change (∫ x, ‖timeJet n (fun y => f (y - wedgeCoordinates.symm a)) x‖) ≤ _
  rw [timeJet_sub, integral_sub_right_eq_self (fun x => ‖timeJet n f x‖)]
  exact hb n

theorem shiftRealTest_inside (a : Wedge.Point) {O : Set Wedge.Point} {f : RealTest}
    (hf : Inside (wedgeCoordinates ⁻¹' Wedge.shifted a O) f) :
    Inside (wedgeCoordinates ⁻¹' O) (shiftRealTest a f) := by
  let e := Homeomorph.subRight (wedgeCoordinates.symm a)
  refine ⟨hf.1.comp_homeomorph e, fun x hx => ?_⟩
  change x ∈ tsupport (⇑f ∘ e) at hx
  rw [tsupport_comp_eq_preimage] at hx
  have h := hf.2 hx
  change wedgeCoordinates (x - wedgeCoordinates.symm a) + a ∈ O at h
  change wedgeCoordinates x ∈ O
  simpa only [map_sub, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel] using h

def shiftLetter {q : ℝ} (a : Wedge.Point) (p : Letter (windows q)) : Letter (windows q) :=
  (p.1, ⟨shiftRealTest a p.2.val, shiftRealTest_gevrey a p.2.property⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
