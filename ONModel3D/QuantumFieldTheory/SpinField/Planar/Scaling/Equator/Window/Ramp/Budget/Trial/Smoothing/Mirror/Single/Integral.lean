module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cube
import Mathlib.Tactic.Ring

/-! Integrate the two private signs and restore the exterior weight.
The record kernel remains visible before summing the bond tables. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate
open Record

variable {Ω : Finset Site} {o : ↥Ω} {s : Side} {F : Angles Ω → ℝ}


theorem integral (hs : Record.Ready o s) (hF : Continuous F) (hf : Record.Reads s F)
    (ω : BondState s.area) :
    (∫ a, Record.value o s F ω a ∂XY.product ↥Ω) =
      (∫ a, (sample Ω (kernel ω) a * F a) * induced betaChi o Ω a ∂XY.product ↥Ω) /
        Record.total o := by
  let S := region Ω s.area
  let J := XY.freeCoupling betaChi Ω Ω
  let W := graphWeight (first o) (last o) (Uncolored.outside S (first o) (last o) J)
  let G := pinned S W
  have hG : Continuous G := continuous_pinned _ (continuous_graphWeight ..)
  have hg (a b : Angles Ω) (he : ∀ i ∈ region Ω s.wall, a i = b i) :
      G a = G b := hs.boundary.pin he
  have hc := Cluster.integral o hs.inside hs.window hs.wall ω hF hG hf hg
  unfold Record.value
  rw [integral_div]
  change (∫ a, Cluster.inner o ω a * (∑ u, ∑ v, Cluster.read o s.window s.wall ω F a u v *
    G (Cluster.rotate o s.window ω a u v)) ∂XY.product ↥Ω) / _ = _
  rw [hc, ← show copies Ω = (Fintype.card (↥Ω → Bool) : ℝ)^2 from rfl,
    mul_div_mul_left _ _ (copies_pos Ω).ne']
  have hh := integral_pinned S (show Continuous (induced betaChi o Ω) from
    continuous_graphWeight ..) ((continuous_sample (continuous_kernel ω)).fun_mul hF)
    (fun a b he => congrArg₂ (· * ·) (sample_depends hs.inside (kernel_support ω) a b he)
      (hf a b fun i hi => he i (region_mono hs.window hi)))
  refine congrArg (· / Record.total o) (Eq.trans ?_ hh)
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  change Cluster.inner o ω a * (F a * G a) = _ * pinned S (graphWeight (first o) (last o) J) a
  rw [Uncolored.pinned_split]
  unfold Cluster.inner G W S J
  ring

theorem mass_eq (hs : Record.Ready o s) (ω : BondState s.area) :
    (∫ a, Record.value o s (fun _ => 1) ω a ∂XY.product ↥Ω) =
      ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Ω).toMeasure := by
  have he := Cube.average o (continuous_kernel ω) (fun _ _ h =>
    kernel_support ω fun i hi => h i (hs.inside hi))
  rw [integral hs continuous_const (fun _ _ _ => rfl)]
  simpa only [mul_one,Record.total] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single
