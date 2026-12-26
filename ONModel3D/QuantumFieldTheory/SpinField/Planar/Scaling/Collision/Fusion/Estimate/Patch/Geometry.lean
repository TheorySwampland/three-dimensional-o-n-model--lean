module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! Three independent cubes at the inner scale. The two smaller
centers are zero and four times the cube radius, so the short
displacement remains between one and six cube radii for every pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch

open NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open QFTInfra.LatticeMaximalCorrelation (coord_le_dist_zero)

variable {r t : ℕ} {u v y : Site}

private theorem gap {x y : Site} {k : ℕ} (h : (k:ℤ) ≤ x 0 - y 0) :
    (k:ℝ) ≤ dist x y := by
  have he : (k:ℝ) ≤ ((x-y) 0 : ℝ) := by
    rw [Pi.sub_apply, Int.cast_sub]
    exact_mod_cast h
  simpa only [dist_eq_norm, sub_zero] using
    he.trans ((le_abs_self _).trans (coord_le_dist_zero (x-y) 0))

private def shifted (r t : ℕ) := (box t).image fun w => (Pi.single 0 (2*(r:ℤ)) : Site) + w

private theorem shifted_mem (ht : 16*t ≤ r) (hu : u ∈ shifted r t) :
    u ∈ box (5*r/2) ∧ 2*(r:ℤ) - t ≤ u 0 := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
  have h := (box_mem_iff _ _).mp hw
  constructor
  · apply (box_mem_iff _ _).mpr
    intro i
    have := h i
    simp only [Pi.single_apply, Pi.add_apply]
    split <;> omega
  · have := h 0
    rw [Pi.add_apply, Pi.single_eq_same]
    omega

private theorem separation {δ : ℝ} (ht : 16*t ≤ r) (hδ : δ * (r:ℝ) ≤ t)
    (hu : u ∈ shifted r t) (hv : v ∈ box t) :
    Apart r δ u v (Charge.Cube.right t) ∧ (r:ℝ) ≤ dist v u ∧
      ∀ y ∈ Charge.Cube.right t, v-y ∈ box (6*t) ∧ (t:ℝ) ≤ dist v y := by
  obtain ⟨hU,hu'⟩ := shifted_mem ht hu
  have hv' := (box_mem_iff _ _).mp hv
  have hv₀ := hv' 0
  have htr : (t:ℝ) ≤ r := Nat.cast_le.mpr (by omega)
  have huv : (r:ℝ) ≤ dist u v := gap (by omega)
  have hvy (y : Site) (hy : y ∈ Charge.Cube.right t) : (t:ℝ) ≤ dist v y := by
    have := Charge.Cube.coord_right hy
    rw [dist_comm]
    exact gap (by omega)
  refine ⟨⟨hU,Critical.Cut.box_subset (by omega : t ≤ 5*r/2) hv,
    Charge.Cube.subset_right (by omega), hδ.trans (htr.trans huv), ?_,
    fun y hy => hδ.trans (hvy y hy)⟩, (dist_comm u v) ▸ huv, fun y hy => ⟨?_,hvy y hy⟩⟩
  · intro y hy
    have := Charge.Cube.coord_right hy
    exact hδ.trans (gap (by omega))
  · have hy' := (box_mem_iff _ _).mp (Charge.Cube.subset_right le_rfl hy)
    apply (box_mem_iff _ _).mpr
    intro i
    have := hv' i
    have := hy' i
    rw [Pi.sub_apply]
    omega

/-- Choose all three sets before their labels. The common volume
fraction and the minimum-distance fraction are independent of i. -/
theorem boxes (d : ℕ) (hd : 4 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, d ≤ i → ∃ U V Y : Finset Site,
      δ * ((2:ℝ)^i)^3 ≤ U.card ∧ δ * ((2:ℝ)^i)^3 ≤ V.card ∧
      δ * ((2:ℝ)^i)^3 ≤ Y.card ∧
      ∀ u ∈ U, ∀ v ∈ V, Apart (2^i) δ u v Y ∧ ((2^i:ℕ):ℝ) ≤ dist v u ∧
        ∀ y ∈ Y, v-y ∈ box (6 * 2^(i-d)) ∧ (2:ℝ)^(i-d) ≤ dist v y := by
  let δ := 1 / ((2:ℝ)^d)^3
  refine ⟨δ, by positivity, fun i hi => ?_⟩
  let t := 2^(i-d)
  have he : (2:ℕ)^i = 2^d * t := by unfold t; rw [← pow_add, Nat.add_sub_of_le hi]
  have he' : (2:ℝ)^i = 2^d * t := by exact_mod_cast he
  have ht : 16*t ≤ 2^i :=
    (Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < 2) hd)).trans_eq he.symm
  have hδ : δ * ((2^i:ℕ):ℝ) ≤ t := by
    rw [Nat.cast_pow, Nat.cast_two, he', ← mul_assoc]
    apply mul_le_of_le_one_left (Nat.cast_nonneg _)
    unfold δ
    rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  have hvol : δ * ((2:ℝ)^i)^3 ≤ (box t).card := by
    rw [box_card, he', mul_pow, ← mul_assoc, show δ * ((2:ℝ)^d)^3 = 1 from
      div_mul_cancel₀ _ (by positivity), one_mul]
    exact_mod_cast Nat.pow_le_pow_left (by omega : t ≤ 2*t+1) 3
  have hs : (shifted (2^i) t).card = (box t).card :=
    Finset.card_image_of_injective _ (add_right_injective _)
  refine ⟨shifted (2^i) t, box t, Charge.Cube.right t, by rw [hs]; exact hvol, hvol,
    by rw [Charge.Cube.card_right]; exact hvol, fun u hu v hv => ?_⟩
  simpa only [t, Nat.cast_pow, Nat.cast_two] using separation ht hδ hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch
end
