module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Canonical

/-! Pull a compact scalar test to the centered unit sphere and back. No global Kelvin transformation of a sampled field is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Finset Critical
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good)
open Letter.Period.Magnetic.Initial.Window (change_scale image)
open scoped Classical

variable {f : RealTest} {n : ℕ} {Δ : ℝ} (c : Point 2) (r : Spacing)

def inward (f : RealTest) :=
  Dilation.probe r (f.compSubConstCLM ℝ (-c))

def outward (f : RealTest) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space r).symm f).compSubConstCLM ℝ c

def conjugate (Δ : ℝ) (f : RealTest) :=
  outward c r (kelvin Δ (inward c r f))

theorem inward_apply (f : RealTest) (y : Point 2) :
    inward c r f y = f (r.val • y + c) := by
  change f (r.val • y - -c) = _
  rw [sub_neg_eq_add]

theorem outward_apply (f : RealTest) (x : Point 2) :
    outward c r f x = f (r.val⁻¹ • (x-c)) := rfl

theorem outward_image (f : RealTest) (y : Point 2) :
    outward c r f (r.val • y + c) = f y := by
  rw [outward_apply,add_sub_cancel_right,inv_smul_smul₀ r.property.ne']

theorem inward_good (hc : HasCompactSupport ⇑f) (ho : c ∉ tsupport ⇑f) :
    Good (inward c r f) := by
  have ht : tsupport ⇑(inward c r f) ⊆
      (fun y : Point 2 => r.val • y + c) ⁻¹' tsupport ⇑f := by
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).preimage (by fun_prop))
    exact subset_tsupport _ (fun h => hy ((inward_apply c r f y).trans h))
  refine ⟨?_,fun h => ho ?_⟩
  · have he : ⇑(inward c r f) = fun y => f (r.val • y + c) := funext (inward_apply c r f)
    rw [he]
    exact (hc.comp_homeomorph (Homeomorph.addRight c)).comp_smul r.property.ne'
  simpa only [Set.mem_preimage,smul_zero,zero_add] using ht h

theorem conjugate_compact (hc : HasCompactSupport ⇑f) (ho : c ∉ tsupport ⇑f) (Δ : ℝ) :
    HasCompactSupport ⇑(conjugate c r Δ f) :=
  (((kelvin_acts Δ).good (inward_good c r hc ho)).1.comp_homeomorph
    (Dilation.space r).symm.toHomeomorph).comp_homeomorph (Homeomorph.subRight c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
