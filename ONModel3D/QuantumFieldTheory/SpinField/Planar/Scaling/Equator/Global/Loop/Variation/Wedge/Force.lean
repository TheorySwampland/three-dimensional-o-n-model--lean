module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The right-angle force may be read at any depth beyond a fixed
multiple of the horizontal scale. Both the multiple and the cutoff
scale are chosen after specifying the desired coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Filter Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat
open Reverse.Bootstrap
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

theorem force (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ B ≥ (0:ℝ), ∃ L ≥ (1:ℝ), ∀ᶠ r in atTop, ∀ T H : ℝ, L*r < T → 0 < H →
      r * Force.F (entropy ν) T H (2*r) ≤ B + ε*future (budget (entropy ν)) r := by
  have hs := Plane.strip hν
  obtain ⟨he,hf,⟨_,hk,hh⟩,_⟩ := Envelope.inputs hν
  obtain ⟨hw,hv,hm⟩ := Envelope.budget_info hs he hk hh
  obtain ⟨_,hC,h⟩ := Envelope.modulus hν
  obtain ⟨κ,hκ,hu,A,hA,ha⟩ := slit hC h (Envelope.plane hν) hv hm (half_pos hε)
  obtain ⟨M,hM,ht⟩ := depth hs he hk hh hw (half_pos hε)
  obtain ⟨_,_,hc,hd,hS⟩ := Prior.rectangle
  obtain ⟨C,hc'⟩ := Force.Depth.bound (Plane.box hν) hs.translate hc hd hS hκ hu hs he hf hk hh hM
  refine ⟨|C|+A,by positivity,2*M+1,by linarith only [hM],?_⟩
  filter_upwards [hc', eventually_gt_atTop (0:ℝ)] with r hu hr T H hT hH
  linarith only [hu T H hT hH, ha r hr, ht r hr, le_abs_self C]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
