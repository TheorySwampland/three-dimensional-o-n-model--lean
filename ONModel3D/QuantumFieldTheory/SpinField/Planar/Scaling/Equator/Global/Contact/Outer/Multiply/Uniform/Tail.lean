module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Layer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The high-digit projection has the same quadratic vacuum bound in the
free state and the finite free boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Plane (block layer sample)
open Plane.Bridge (Config)
open Plane.Weight (price price_nonneg)

theorem vacuumAt_uniformOnRegion_free_sq {ν : ProbabilityMeasure Config} {β : ℝ}
    (hν : IsFreeBoundaryState β ν) {F D : Finset Plane.Bit} (hF : F ⊆ D) :
    ‖vacuumAt ν D - uniformOnRegion hF (vacuumAt ν D)‖ ^ 2 ≤
      2 * (∑ i ∈ F, price β i.2)^2 :=
  vacuumAt_uniformOnRegion_sq ν hF (fun i => price β i.2)
    (fun i _ => price_nonneg β i.2) (fun i _ => Plane.Weight.free_pair hν i)

theorem vacuumAt_uniformOnRegion_sample_sq (n : ℕ) {F D : Finset Plane.Bit} (hF : F ⊆ D)
    (hLayer : ∀ i ∈ F, i.1 ∈ layer n) :
    ‖vacuumAt (sample n) D - uniformOnRegion hF (vacuumAt (sample n) D)‖ ^ 2 ≤
      2 * (∑ i ∈ F, price betaChi i.2)^2 :=
  vacuumAt_uniformOnRegion_sq (sample n) hF (fun i => price betaChi i.2)
    (fun i _ => price_nonneg betaChi i.2)
    (fun i hi => Plane.Weight.sample_pair n i (hLayer i hi))

private theorem price_sq_le_quota (β : ℝ) (A : Finset Sweep.Site) {k m : ℕ} (hk : k ≤ m) :
    2 * (∑ i ∈ block m A \ block k A, price β i.2)^2 ≤ (Plane.Tail.quota β A k)^2 / 8 := by
  have h := Plane.Tail.remainder β A hk
  rw [← Finset.mul_sum] at h
  have hsum : (∑ i ∈ block m A \ block k A, price β i.2) ≤ Plane.Tail.quota β A k / 4 := by
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by simpa only [mul_comm] using h)
  have hs := Finset.sum_nonneg (s := block m A \ block k A) fun i _ => price_nonneg β i.2
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsum 2) zero_le_two).trans_eq ?_
  ring

theorem vacuumAt_uniform_digits_free_sq {ν : ProbabilityMeasure Config} {β : ℝ}
    (hν : IsFreeBoundaryState β ν) (A : Finset Sweep.Site) {k m : ℕ} (hk : k ≤ m)
    {D : Finset Plane.Bit} (hF : block m A \ block k A ⊆ D) :
    ‖vacuumAt ν D - uniformOnRegion hF (vacuumAt ν D)‖ ^ 2 ≤ (Plane.Tail.quota β A k)^2 / 8 :=
  (vacuumAt_uniformOnRegion_free_sq hν hF).trans (price_sq_le_quota β A hk)

theorem vacuumAt_uniform_digits_sample_sq (A : Finset Sweep.Site) {k m n j : ℕ} (hk : k ≤ m)
    (hF : block m A \ block k A ⊆ block j (layer n)) :
    ‖vacuumAt (sample n) _ - uniformOnRegion hF (vacuumAt (sample n) _)‖ ^ 2 ≤
      (Plane.Tail.quota betaChi A k)^2 / 8 :=
  (vacuumAt_uniformOnRegion_sample_sq n hF fun _ hi => (Plane.mem_block.mp (hF hi)).1).trans
    (price_sq_le_quota betaChi A hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
