module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Translation

/-! An aligned product at depth s is small relative to every two-point
function at distance at most r, once s/r is large. The only relative
growth estimate used here is the sliding bound for the box sum. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open PhaseDiagram Filter QuantumFieldTheory.SpinField
open NonGaussian (IsBoundaryPhase)
open NonGaussian.Threshold (boxDensity boxDensity_pos boxSum_scale free_boundary beta_pos)
open Planar.Scaling.Thermal.Dose (arm arm_nonneg arm_translate arm_antitone)
open Critical (slidingConstant mem_box_norm)

variable {β δ : ℝ} {u v : Site} {k r s d : ℕ}

private theorem center (hβ : 0 ≤ β) (h : v-u ∈ box s) (hs : s+s ≤ d) :
    u ∈ move v (box d) ∧ arm β (move v (box d)) u ≤ arm β (box s) 0 := by
  have he : move u (box s) ⊆ move v (box d) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change u + y ∈ move v (box d)
    rw [show u + y = v + (u-v+y) by abel, mem_move, mem_box_norm]
    have ht : ‖u-v‖ ≤ (s:ℝ) := by rw [norm_sub_rev]; exact mem_box_norm.mp h
    exact (norm_add_le _ _).trans ((add_le_add ht (mem_box_norm.mp hy)).trans
      (by exact_mod_cast hs))
  have hu : u ∈ move u (box s) := by
    simpa using (mem_move u 0).mpr (show (0:Site) ∈ box s from
      mem_box_norm.mpr (by rw [norm_zero]; positivity))
  exact ⟨he hu,(arm_antitone hβ he hu).trans_eq (arm_translate β _ _)⟩

theorem double_arm (hβ : 0 ≤ β) (h : v-u ∈ box s) (hs : s+s ≤ d) :
    let D := move v (box d)
    u ∈ D ∧ v ∈ D ∧ arm β D u * arm β D v ≤ arm β (box s) 0 ^ 2 := by
  obtain ⟨hu,hu'⟩ := center hβ h hs
  obtain ⟨hv,hv'⟩ := center hβ (show v-v ∈ box s from mem_box_norm.mpr (by simp)) hs
  exact ⟨hu,hv,(mul_le_mul hu' hv' (arm_nonneg hβ hv)
    ((arm_nonneg hβ hu).trans hu')).trans_eq (sq _).symm⟩

variable [IsBoundaryPhase β]

private theorem density_scale (hr : 1 ≤ r) (hk : 1 ≤ k) (hs : k*r ≤ s) :
    (k:ℝ) * boxDensity (XY.freeState β) s ≤
      slidingConstant * boxDensity (XY.freeState β) r := by
  have hrs := (Nat.le_mul_of_pos_left r hk).trans hs
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hr.trans hrs)
  have hν := free_boundary (β := β)
  apply le_of_mul_le_mul_right _ hr'
  calc
    _ = ((k:ℝ)*r) * boxDensity (XY.freeState β) s := by ring
    _ ≤ (s:ℝ) * boxDensity (XY.freeState β) s := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hs) (boxDensity_pos hν (hr.trans hrs)).le
    _ = NonGaussian.boxSum (XY.freeState β) s / (s:ℝ)^2 := by rw [boxDensity]; field_simp
    _ ≤ _ := (boxSum_scale hν hr hrs).trans_eq (by rw [boxDensity]; field_simp)

/-- First choose the desired relative error. Then choose the scale ratio,
independently of the eventual mesh and the positions of the two endpoints. -/
theorem Arm.small (ha : Arm β) (hd : Density β) (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ s : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → k*r ≤ s →
      ∀ w ∈ box r, arm β (box s) 0 ^ 2 ≤ δ * spinTwoPoint (XY.freeState β) w := by
  obtain ⟨C,hC,h⟩ := ha
  obtain ⟨c,hc,h'⟩ := hd 1
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C*slidingConstant / (δ*c)))).exists
  have hK := (div_le_iff₀ (mul_pos hδ hc)).mp hk'
  refine ⟨k,hk,?_⟩
  filter_upwards [h] with s hs r hr hkr w hw
  refine hs.trans ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  calc
    _ = C * ((k:ℝ) * boxDensity (XY.freeState β) s) := by ring
    _ ≤ C * (slidingConstant * boxDensity (XY.freeState β) r) :=
      mul_le_mul_of_nonneg_left (density_scale hr hk hkr) hC.le
    _ = C * slidingConstant * boxDensity (XY.freeState β) r := by ring
    _ ≤ k * (δ*c) * boxDensity (XY.freeState β) r := mul_le_mul_of_nonneg_right hK
      (boxDensity_pos free_boundary hr).le
    _ = k * (δ * (c * boxDensity (XY.freeState β) r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h' r hr w (by simpa using hw)) hδ.le) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
