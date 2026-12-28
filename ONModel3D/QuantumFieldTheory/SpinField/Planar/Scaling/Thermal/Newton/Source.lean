module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Annulus

/-! Sample each source with the susceptibility of its own row. The
resulting graph comparison holds for every finite volume and every
nonnegative strength, even when the field is very large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Decay.Flat QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Planar.Current (standardCurvature)

def fieldAt (β : Band) (j : ℕ) : SpinConfiguration 2 → Field 2 :=
  latticeField (varianceUnit _ (input β).positive.twoPoint_nonneg) (mesh j)

theorem continuous_fieldAt (β : Band) (j : ℕ) : Continuous (fieldAt β j) :=
  continuous_latticeField _ _

def source (β : Band) (j : ℕ) (t : ℝ) (Ω : Finset Site) (f : RealTest) (x : ↥Ω) : ℝ :=
  t * sampleCoeff (XY.freeState β) (mesh j) f x.val

theorem source_add (β : Band) (j : ℕ) (t : ℝ) (Ω : Finset Site) (f g : RealTest) :
    source β j t Ω (f + g) = source β j t Ω f + source β j t Ω g := by
  funext x
  simp only [source, sampleCoeff, add_apply, mul_add, Pi.add_apply]

theorem source_nonneg (β : Band) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : Finset Site)
    {f : RealTest} (hf : ∀ x, 0 ≤ f x) (x : ↥Ω) : 0 ≤ source β j t Ω f x :=
  mul_nonneg ht (mul_nonneg (amplitude_pos (input β).positive.twoPoint_nonneg
    (meshRadius_pos _)).le (hf _))

private theorem sample_box (j k : ℕ) (x : Site) :
    x ∈ box (k * 2 ^ j) ↔ ‖latticePoint (mesh j).val x‖ ≤ (k : ℝ) := by
  rw [mem_box_norm, norm_latticePoint (mesh j).property.le, dist_zero_right, mesh_val,
    inv_mul_le_iff₀ (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

theorem source_bound {f g : RealTest} (hs : Separated f g) (β : Band) {j : ℕ}
    (hj : 2 ≤ 2 ^ j) {t : ℝ} (ht : 0 ≤ t) (Ω : Finset Site) :
    Planar.Current.Twist.latticeCross Ω β (source β j t Ω f) (source β j t Ω g) ≤
      6 * standardCurvature (2 ^ j) := by
  refine Planar.Current.Twist.latticeCross_le _ hj (in_band β.property).1.le β.property.2
    (source_nonneg β j ht Ω hs.left) (source_nonneg β j ht Ω hs.right) ?_ ?_
  · intro x hx
    have he : f (latticePoint (mesh j).val x.val) = 0 := by
      by_contra h
      apply hx
      simpa only [one_mul,Nat.cast_one] using
        (sample_box j 1 x.val).mpr (by simpa only [Nat.cast_one] using hs.near _ h)
    rw [source,sampleCoeff,he,mul_zero,mul_zero]
  · intro x hx
    have he : g (latticePoint (mesh j).val x.val) = 0 := by
      by_contra h
      exact (hs.far _ h).1.not_ge (by exact_mod_cast (sample_box j 4 x.val).mp hx)
    rw [source,sampleCoeff,he,mul_zero,mul_zero]

/-- For a sufficiently large spin volume there is no truncation
remainder in the projection. -/
theorem projection_source (β : Band) (j : ℕ) (t : ℝ) {Ω : Finset Site}
    (hΩ : box (12 * 2 ^ j) ⊆ Ω) {f : RealTest} (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 12)
    (i : Fin (2 : ℕ+)) (η : Pattern 2 Ω) :
    LeeYang.projection (source β j t Ω f) i η =
      t * fieldAt β j (fillRegion Ω XY.aligned η) (componentTest i f) := by
  let σ := fillRegion Ω XY.aligned η
  have hF := isLatticeField (N := 2) (varianceUnit _ (input β).positive.twoPoint_nonneg)
  have he := (hasSum_component hF (mesh j) σ i f).unique
    (hasSum_sum_of_ne_finset_zero (s := Ω) fun x hx => by
      have hz : f (latticePoint (mesh j).val x) = 0 := by
        by_contra h
        exact hx (hΩ ((sample_box j 12 x).mpr (by exact_mod_cast hf _ h)))
      rw [hz,zero_mul,mul_zero])
  change _ = t * fieldAt β j σ (componentTest i f)
  rw [fieldAt,he,← Finset.sum_coe_sort,Finset.mul_sum,LeeYang.projection]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : σ x.val = η x := by simp [σ, fillRegion, x.property]
  rw [hx,source,sampleCoeff,mul_assoc,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton
end
