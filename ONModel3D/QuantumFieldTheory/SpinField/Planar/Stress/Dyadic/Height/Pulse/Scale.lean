module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! # Converting the block length to a dose interval

At criticality the growth lower bound applies at every radius.
Together with the sliding upper bound this places the physical
susceptibility ratio in the interval required by the shell estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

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

variable {ν : Grid.Law} {η c C m ℓ : ℝ} {B l : ℕ}

theorem block_bounds (hm : 100 ≤ m) (hℓ : 4 ≤ ℓ) :
    m * ℓ ≤ width ⌊m * ℓ⌋₊ ∧ (width ⌊m * ℓ⌋₊ : ℝ) ≤ 3 * (m * ℓ) := by
  have h : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hl := Nat.lt_floor_add_one (m * ℓ)
  have hu := Nat.floor_le (zero_le_one.trans h)
  rw [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor <;> linarith

theorem radius_ratio (hm : 100 ≤ m) (hℓ : 4 ≤ ℓ) :
    1 ≤ 2 * ⌊ℓ⌋₊ ∧
    m / 2 ≤ (width ⌊m * ℓ⌋₊ : ℝ) / ↑(2 * ⌊ℓ⌋₊) ∧
    (width ⌊m * ℓ⌋₊ : ℝ) / ↑(2 * ⌊ℓ⌋₊) ≤ 3 * m := by
  have hp : (0:ℝ) ≤ m := by linarith
  have hl : ℓ ≤ 2 * (⌊ℓ⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one ℓ]
  have hn : 1 ≤ 2 * ⌊ℓ⌋₊ := by
    have : ((1:ℕ):ℝ) ≤ ↑(2 * ⌊ℓ⌋₊ : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hpos : (0:ℝ) < ↑(2 * ⌊ℓ⌋₊ : ℕ) := Nat.cast_pos.mpr hn
  refine ⟨hn,(le_div_iff₀ hpos).mpr ?_,(div_le_iff₀ hpos).mpr ?_⟩
  · push_cast
    linarith only [(block_bounds hm hℓ).1,
      mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ ℓ by linarith)) hp]
  push_cast
  linarith only [(block_bounds hm hℓ).2,mul_le_mul_of_nonneg_left hl hp]

theorem power_lower {x : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hm : 100 ≤ m) (hl : 2 * (2 / c)^2 ≤ m) (hx : m / 2 ≤ x) :
    m ≤ c * x ^ (3 / 2 + η) := by
  have hp : 0 < m / 2 := by linarith
  have hq : 1 ≤ x := by linarith
  have hu := Real.le_sqrt_of_sq_le (show (2 / c)^2 ≤ m / 2 by linarith)
  have he : m = c * ((m / 2) * (2 / c)) := by field_simp
  calc
    m = _ := he
    _ ≤ c * ((m / 2) * Real.sqrt (m / 2)) := by gcongr
    _ = c * (m / 2) ^ ((3:ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add hp,Real.rpow_one]
    _ ≤ c * x ^ ((3:ℝ)/2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hx (by norm_num)) hc.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (le_add_of_nonneg_right hη.le)) hc.le

theorem regular_of_growth (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < c)
    (hg : Reheat.Growth η c C) :
    ∀ R, Charge.Regular (boxSum ν) (3/2+η) c⁻¹ R := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact hg.regular hc

theorem dose_bounds_regular (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) c R) (hm : 100 ≤ m) (hlo : 2 * (2 / c⁻¹)^2 ≤ m)
    (hup : 9 * slidingConstant ≤ m) (hl : 1 ≤ l)
    (he : m / 2 ≤ (B:ℝ) / l) (hf : (B:ℝ) / l ≤ 3 * m) :
    m ≤ boxSum ν B / boxSum ν l ∧ boxSum ν B / boxSum ν l ≤ m ^ 3 := by
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hu : l ≤ B := by
    have hu := (le_div_iff₀ hp).mp (show 1 ≤ (B:ℝ) / l by linarith)
    rw [one_mul] at hu
    exact_mod_cast hu
  have hb : (0:ℝ) < B := hp.trans_le (Nat.cast_le.mpr hu)
  have hx := Threshold.boxSum_pos hν l
  constructor
  · have ht := hg B l hl hu
    rw [← inv_div,Real.inv_rpow (by positivity),
      show c = (c⁻¹)⁻¹ by rw [inv_inv],← mul_inv,le_inv_mul_iff₀ (by positivity)] at ht
    apply (le_div_iff₀ hx).mpr
    exact (mul_le_mul_of_nonneg_right (power_lower hη (inv_pos.mpr hc) hm hlo he) hx.le).trans ht
  have ht := (div_le_iff₀ (sq_pos_of_pos hb)).mp (Threshold.boxSum_scale hν hl hu)
  have hs := slidingConstant_pos
  apply (div_le_iff₀ hx).mpr
  refine ht.trans ?_
  calc
    _ = slidingConstant * ((B:ℝ) / l)^2 * boxSum ν l := by field_simp
    _ ≤ slidingConstant * (3 * m)^2 * boxSum ν l := by gcongr
    _ = 9 * slidingConstant * m^2 * boxSum ν l := by ring
    _ ≤ m * m^2 * boxSum ν l := by gcongr
    _ = _ := by ring

theorem actual_dose_regular (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) c R) (hm : 100 ≤ m) (hlo : 2 * (2 / c⁻¹)^2 ≤ m)
    (hup : 9 * slidingConstant ≤ m) (N : Nets) (b : Bool) :
    let B := width ⌊m * N.length b⌋₊
    m ≤ unitDose N ν b (boxSum ν B) ∧ unitDose N ν b (boxSum ν B) ≤ m^3 := by
  obtain ⟨hl,he,hf⟩ := radius_ratio hm (N.length_four b)
  exact dose_bounds_regular hν hη hc hg hm hlo hup hl he hf

theorem dose_bounds (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hc : 0 < c)
    (hg : Reheat.Growth η c C) (hm : 100 ≤ m) (hlo : 2 * (2 / c)^2 ≤ m)
    (hup : 9 * slidingConstant ≤ m) (hl : 1 ≤ l)
    (he : m / 2 ≤ (B:ℝ) / l) (hf : (B:ℝ) / l ≤ 3 * m) :
    m ≤ boxSum ν B / boxSum ν l ∧ boxSum ν B / boxSum ν l ≤ m ^ 3 := by
  have hl' := regular_of_growth hν hc hg
  exact dose_bounds_regular hν hη (inv_pos.mpr hc) hl' hm (by simpa only [inv_inv] using hlo) hup hl he hf

theorem actual_dose (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hc : 0 < c)
    (hg : Reheat.Growth η c C) (hm : 100 ≤ m) (hlo : 2 * (2 / c)^2 ≤ m)
    (hup : 9 * slidingConstant ≤ m) (N : Nets) (b : Bool) :
    let B := width ⌊m * N.length b⌋₊
    m ≤ unitDose N ν b (boxSum ν B) ∧ unitDose N ν b (boxSum ν B) ≤ m^3 := by
  obtain ⟨hl,he,hf⟩ := radius_ratio hm (N.length_four b)
  exact dose_bounds hν hη hc hg hm hlo hup hl he hf

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
