module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! The dose of one block lies between two powers of the block multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius
open Scaling.Thermal

namespace Band
open Stress.Fixed.Construction.Mesh.Root.Block.Band

variable {ν : Grid.Law} {η c C m ℓ : ℝ} {B l : ℕ}

theorem dose_bounds_regular (hν : Row β ν) (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ R : ℕ, (R:ℝ) * Thermal.m β ≤ 1 → Charge.Regular (boxSum ν) (3/2+η) c R) (hm : 100 ≤ m) (hlo : 2 * (2 / c⁻¹)^2 ≤ m)
    (hup : 9 * slidingConstant ≤ m) (hl : 1 ≤ l) (hB : (B:ℝ) * Thermal.m β ≤ 1)
    (he : m / 2 ≤ (B:ℝ) / l) (hf : (B:ℝ) / l ≤ 3 * m) :
    m ≤ boxSum ν B / boxSum ν l ∧ boxSum ν B / boxSum ν l ≤ m ^ 3 := by
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hu : l ≤ B := by
    have hu := (le_div_iff₀ hp).mp (show 1 ≤ (B:ℝ) / l by linarith)
    rw [one_mul] at hu
    exact_mod_cast hu
  have hb : (0:ℝ) < B := hp.trans_le (Nat.cast_le.mpr hu)
  have hx := hν.boxSum_pos l
  constructor
  · have ht := hg B hB l hl hu
    rw [← inv_div,Real.inv_rpow (by positivity),
      show c = (c⁻¹)⁻¹ by rw [inv_inv],← mul_inv,le_inv_mul_iff₀ (by positivity)] at ht
    apply (le_div_iff₀ hx).mpr
    exact (mul_le_mul_of_nonneg_right (power_lower hη (inv_pos.mpr hc) hm hlo he) hx.le).trans ht
  have ht := (div_le_iff₀ (sq_pos_of_pos hb)).mp (hν.boxSum_scale hl hu)
  have hs := slidingConstant_pos
  apply (div_le_iff₀ hx).mpr
  refine ht.trans ?_
  calc
    _ = slidingConstant * ((B:ℝ) / l)^2 * boxSum ν l := by field_simp
    _ ≤ slidingConstant * (3 * m)^2 * boxSum ν l := by gcongr
    _ = 9 * slidingConstant * m^2 * boxSum ν l := by ring
    _ ≤ m * m^2 * boxSum ν l := by gcongr
    _ = _ := by ring

theorem actual_dose_regular (hν : Row β ν) (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ R : ℕ, (R:ℝ) * Thermal.m β ≤ 1 → Charge.Regular (boxSum ν) (3/2+η) c R) (hm : 100 ≤ m) (hlo : 2 * (2 / c⁻¹)^2 ≤ m)
    (hup : 9 * slidingConstant ≤ m) (N : Nets) (b : Bool)
    (hB : (width ⌊m * N.length b⌋₊ : ℝ) * Thermal.m β ≤ 1) :
    let B := width ⌊m * N.length b⌋₊
    m ≤ unitDose N ν b (boxSum ν B) ∧ unitDose N ν b (boxSum ν B) ≤ m^3 := by
  obtain ⟨hl,he,hf⟩ := radius_ratio hm (N.length_four b)
  exact dose_bounds_regular hν hη hc hg hm hlo hup hl hB he hf

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
