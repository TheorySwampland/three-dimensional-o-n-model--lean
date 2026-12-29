module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Terminal.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Terminal.Distance

/-! A comparison of normalized wall responses using the larger of their two marginal densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
open Finset LayerBridge.Surface
open scoped Classical
open LayerBridge.Exterior (read continuous_read)
local notation "Ω" => SpinConfiguration 2
variable {β : ℝ} {ν : ProbabilityMeasure Ω} {W A B V : Finset Site}
    {F G : Ω → ℝ}


private theorem ratio {x y a b D : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : y ≤ x) (hb : |b/y| ≤ 1) (hd : 0 ≤ D)
    (h : |a-b| ≤ D*(x+y)) (h' : |x-y| ≤ D*(x+y)) :
    |a/x - b/y| ≤ 4*D := by
  have he : a/x - b/y = ((a-b) + (b/y)*(y-x))/x := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hx,div_le_iff₀ hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_sub_comm y x]
  have hl := mul_le_of_le_one_left (abs_nonneg (x-y)) hb
  linarith only [hl,h,h',mul_le_mul_of_nonneg_left hxy hd]

private theorem numerator_gap (β : ℝ) (ν : ProbabilityMeasure Ω) (hf : Test F 1)
    (x y : Pattern 2 W) :
    |numerator β ν W F x - numerator β ν W F y| ≤
      (6 * |β| * ∑ i, ‖(x i).val - (y i).val‖) *
        (windowDensity 2 W (β,ν) x + windowDensity 2 W (β,ν) y) := by
  have hi := weighted β ν hf x
  have hj := weighted β ν hf y
  rw [numerator,numerator,← integral_sub hi hj,windowDensity_apply,windowDensity_apply]
  have hc (y : Pattern 2 W) : Integrable (fun σ => conditionalDensity β W σ y) ν.toMeasure :=
    ((density_continuous β W).comp
      (continuous_id.prodMk (continuous_const (y := y)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_add (hc x) (hc y),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub' hj).abs
    (((hc x).add (hc y)).const_mul _) fun σ => ?_)
  simp only [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.2 σ)).trans (density_distance β W σ x y)

theorem variation (β : ℝ) (ν : ProbabilityMeasure Ω) (hf : Test F 1)
    (x y : Pattern 2 W) : |answer β ν W F x - answer β ν W F y| ≤
      24 * |β| * ∑ i, ‖(x i).val - (y i).val‖ := by
  have ht : Test (fun _ : Ω => (1:ℝ)) 1 := ⟨measurable_const,fun _ => by simp⟩
  have h (x y : Pattern 2 W) (hl : windowDensity 2 W (β,ν) y ≤ windowDensity 2 W (β,ν) x) :
      |answer β ν W F x - answer β ν W F y| ≤
        24 * |β| * ∑ i, ‖(x i).val - (y i).val‖ := by
    have hh := numerator_gap β ν hf x y
    have hv := numerator_gap β ν ht x y
    simp only [numerator,one_mul,← windowDensity_apply] at hv
    have he := ratio (windowDensity_pos β ν x) (windowDensity_pos β ν y) hl
      ((test_answer β ν W hf).2 y) (by positivity) hh hv
    exact he.trans_eq (by ring)
  rcases le_total (windowDensity 2 W (β,ν) y) (windowDensity 2 W (β,ν) x) with he|he
  · exact h x y he
  rw [abs_sub_comm]
  have hs (i : ↥W) : ‖(y i).val - (x i).val‖ = ‖(x i).val - (y i).val‖ := norm_sub_rev _ _
  simpa only [hs] using h y x he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
