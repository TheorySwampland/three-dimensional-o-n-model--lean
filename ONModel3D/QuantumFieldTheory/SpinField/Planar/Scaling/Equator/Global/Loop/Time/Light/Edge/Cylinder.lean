module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Tail
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Factor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # High-digit flips on finite cylinder vectors -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open UniqueCFT.Entropy
open Equator.Plane (Bit data sample place mem_block)
open Equator.Plane.Bridge (Row)
open Equator.Plane.Weight (Comparison)
open NonGaussian (betaChi)

theorem norm_sampleAtom_le (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p) (x : Row s) :
    ‖Light.Plane.sampleAtom p x‖ ≤ 1 := by
  have h : ‖Light.Plane.sampleAtom p x‖ ≤ ‖Wave.state.val p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [sample_coord p hs]
    by_cases hq : Wave.restrictBits hs q = x <;> simp [hq]
  exact h.trans (Wave.norm_full _ _).le

/-- Flipping a bit outside the cylinder's support only changes the probability
amplitudes, by an amount controlled by that bit's toll. -/
theorem swap_sampleAtom (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p) (x : Row s)
    {i : Bit} (hi : i ∈ Patch.total p) (hj : i ∉ s) :
    ‖swap hi (Light.Plane.sampleAtom p x) - Light.Plane.sampleAtom p x‖ ≤
      toll i * ‖Light.Plane.sampleAtom p x‖ := by
  let v := Light.Plane.sampleAtom p x
  have hc : Comparison (sample p.2.1) (place i.1) betaChi :=
    Equator.Plane.Weight.cube betaChi (Equator.Plane.Weight.member.mpr (mem_block.mp hi).1)
  have hcoord (q : Row (Patch.total p)) : ‖(swap hi v - v) q‖ ≤ (cost i - 1) * ‖v q‖ := by
    change ‖swap hi v q - Light.Plane.sampleAtom p x q‖ ≤ _ * ‖Light.Plane.sampleAtom p x q‖
    rw [swap_apply, show v (flip hi q) = Light.Plane.sampleAtom p x (flip hi q) from rfl,
      sample_coord p hs, sample_coord p hs, trim_fixed hs hi q hj]
    by_cases hq : Wave.restrictBits hs q = x
    · simp only [ite_eq_left hq]
      let μ := data (sample p.2.1)
      let a := Real.sqrt (UniqueCFT.Entropy.weight μ q)
      let b := Real.sqrt (UniqueCFT.Entropy.weight μ (flip hi q))
      have hab : a ≤ cost i * b :=
        ratio_root (weight_nonneg _ _) (cost_ge i) (weight_compare hc hi q)
      have h := weight_compare hc hi (flip hi q)
      rw [flip_flip] at h
      have hba : b ≤ cost i * a := ratio_root (weight_nonneg _ _) (cost_ge i) h
      change ‖(b : ℂ) - (a : ℂ)‖ ≤ (cost i - 1) * ‖(a : ℂ)‖
      rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (show 0 ≤ a from Real.sqrt_nonneg _), abs_sub_comm b a]
      exact rel_abs (cost_ge i) hab hba
    · simp [hq]
  have hnorm := of_coord_bound (swap hi v - v) v (0 : Wave.Layer p)
    (b := ‖v‖) (sub_nonneg.mpr (cost_ge i)) (fun q => by simpa using hcoord q) le_rfl (by simp)
  have hpow : cost i ≤ cost i ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (cost_ge i) (by norm_num : 1 ≤ (3 : ℕ))
  refine hnorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1) (by norm_num)

theorem average_sampleAtom (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p) (x : Row s)
    {i : Bit} (hi : i ∈ Patch.total p) (hj : i ∉ s) :
    ‖average hi (Light.Plane.sampleAtom p x) - Light.Plane.sampleAtom p x‖ ≤
      toll i * ‖Light.Plane.sampleAtom p x‖ := by
  let v := Light.Plane.sampleAtom p x
  have he : average hi v - v = (1/2 : ℂ) • (swap hi v - v) := by
    ext q
    change average hi v q - v q = (1/2 : ℂ) * (swap hi v q - v q)
    rw [average_apply, swap_apply]
    ring
  have hhalf : ‖(1/2 : ℂ)‖ ≤ 1 := by rw [norm_div]; norm_num
  change ‖average hi v - v‖ ≤ _
  rw [he, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hhalf).trans (swap_sampleAtom p hs x hi hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
