module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Score.Continuous

/-! The single-end record recovers every test of the window under
the original free law. Its price is summable over the whole family
under the exponential moment of the active clusters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate
open Record

variable {Ω : Finset Site} {o : ↥Ω} {s : Side} {F : Angles Ω → ℝ}


theorem recover (hs : Record.Ready o s) {X : Observable} (hX : Continuous X)
    (hx : DependsOn X (s.window : Set Site)) :
    (∑ ω, ∫ a, Record.value o s (sample Ω X) ω a ∂XY.product ↥Ω) =
      ∫ σ, X σ ∂(XY.freeLaw betaChi Ω).toMeasure := by
  have hΩ := hs.window.trans hs.inside
  have hf : Record.Reads s (sample Ω X) := sample_depends hΩ hx
  have hi (ω : BondState s.area) :
      Integrable (fun a => sample Ω (kernel ω) a * sample Ω X a * induced betaChi o Ω a)
        (XY.product ↥Ω) :=
    (((continuous_sample (continuous_kernel ω)).mul (continuous_sample hX)).mul
      (continuous_graphWeight ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu : DependsOn X (Ω : Set Site) := fun _ _ h => hx fun i hi => h i (hΩ hi)
  simp_rw [integral hs (continuous_sample hX) hf]
  rw [← Finset.sum_div,← integral_finsetSum _ (fun ω _ => hi ω),← Cube.average o hX hu]
  refine congrArg (· / Record.total o) (integral_congr_ae
    (Filter.Eventually.of_forall fun a => ?_))
  have he : (∑ ω : BondState s.area, sample Ω (kernel ω) a) = 1 := sum_kernel s.area _
  dsimp only
  rw [← Finset.sum_mul,← Finset.sum_mul,he,one_mul]

theorem budget (hs : Record.Ready o s)
    (hm : (∑ ω : BondState s.area, 4 ^ Tail.count s.window s.wall ω *
      ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Ω).toMeasure) ≤ 2)
    {ι : Type} [Fintype ι] (H : ι → Angles Ω → ℝ) (hH : ∀ i, Continuous (H i))
    (hh : ∀ z, ∑ i, |H i z| ≤ 2) :
    (∑ i, ∑ ω, ∫ a, price o s (H i) ω a ∂XY.product ↥Ω) ≤ 16 := by
  have hu (ω : BondState s.area) :
      (∑ i, ∫ a, price o s (H i) ω a ∂XY.product ↥Ω) ≤
        8 * (4 ^ Tail.count s.window s.wall ω *
          ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Ω).toMeasure) := by
    have hi (i : ι) : Integrable (price o s (H i) ω) (XY.product ↥Ω) :=
      (Score.continuous_price o s (hH i) ω).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hj : Integrable (Record.value o s (fun _ => 1) ω) (XY.product ↥Ω) :=
      (Score.continuous_value o s continuous_const ω).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [← integral_finsetSum _ (fun i _ => hi i),← mass_eq hs ω,
      ← integral_const_mul,← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun i _ => hi i)
      ((hj.const_mul _).const_mul _) (sum_price o s H hh ω)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun ω _ => hu ω).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 8)).trans (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single
