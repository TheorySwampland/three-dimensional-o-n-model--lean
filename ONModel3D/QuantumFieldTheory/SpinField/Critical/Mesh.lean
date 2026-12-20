module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import NonzeroQFT.Tile

/-! A summable envelope on lattice blocks for arbitrary positive real
meshes, using the same partition as for reciprocal integer spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter QFTInfra.Foundation
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (tileSide tileShape tileIndex tileOrigin tileRemainder tileOrigin_add_remainder
   tileRemainder_mem tileIndex_norm_le latticePoint summable_one_add_latticePoint_norm_pow_inv)

/-- The physical unit box contains about this many lattice spacings
per side. Keep a positive radius even at coarse meshes. -/
def meshRadius (a : Spacing) : ℕ := max 1 ⌊a.val⁻¹⌋₊

theorem meshRadius_pos (a : Spacing) : 0 < meshRadius a :=
  (Nat.zero_lt_one.trans_le (le_max_left _ _))

theorem meshRadius_eq_floor {a : Spacing} (ha : a.val ≤ 1) :
    meshRadius a = ⌊a.val⁻¹⌋₊ := by
  exact max_eq_right (Nat.le_floor (by simpa using (one_le_inv₀ a.property).mpr ha))

theorem meshRadius_reciprocal (n : ℕ) (hn : 0 < n) :
    meshRadius ⟨(n : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hn)⟩ = n := by
  simp only [meshRadius, inv_inv, Nat.floor_natCast, max_eq_right (show 1 ≤ n from hn)]

theorem inv_meshRadius_le (a : Spacing) : (meshRadius a : ℝ)⁻¹ ≤ 2 * a.val := by
  have hpos : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have h1 : (1 : ℝ) ≤ (meshRadius a : ℝ) := by exact_mod_cast meshRadius_pos a
  have h2 : (⌊a.val⁻¹⌋₊ : ℝ) ≤ (meshRadius a : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have h : a.val⁻¹ ≤ 2 * (meshRadius a : ℝ) := by linarith [Nat.lt_floor_add_one a.val⁻¹]
  rw [inv_le_iff_one_le_mul₀ hpos]
  have h' := (inv_le_iff_one_le_mul₀ a.property).mp h
  linarith

theorem meshRadius_mul_le_one {a : Spacing} (ha : a.val ≤ 1) :
    (meshRadius a : ℝ) * a.val ≤ 1 := by
  rw [meshRadius_eq_floor ha, ← le_div_iff₀ a.property, one_div]
  exact Nat.floor_le (inv_nonneg.mpr a.property.le)

theorem meshRadius_tendsto {a : ℕ → Spacing} (ha : Vanishing a) :
    Tendsto (fun j => meshRadius (a j)) atTop atTop := by
  have ht : Tendsto (fun j => (a j).val⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ha,
      Eventually.of_forall fun j => (a j).property⟩)
  exact tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_nat_floor_atTop.comp ht)

/-- A portion of a tile at radius n contains at most n³ sites. -/
theorem card_tile_le {n : ℕ} (hn : 0 < n) {S : Finset Site} {k : Site}
    (h : ∀ x ∈ S, tileIndex n x = k) : S.card ≤ n^3 := by
  have hi : S.card ≤ (tileShape n).card := by
    refine Finset.card_le_card_of_injOn (tileRemainder n)
      (fun x _ => tileRemainder_mem n x) ?_
    intro x hx y hy he
    rw [← tileOrigin_add_remainder n x, ← tileOrigin_add_remainder n y, h x hx, h y hy, he]
  refine hi.trans ?_
  rw [tileShape, Fintype.card_piFinset, Fin.prod_const, Int.card_Ico, sub_zero]
  exact Nat.pow_le_pow_left (by unfold tileSide; omega) _

/-- The displacement within one tile belongs to the original susceptibility box. -/
theorem sub_mem_box_of_tile {n : ℕ} {x y : Site} (h : tileIndex n x = tileIndex n y) :
    y - x ∈ box n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hx := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (tileRemainder_mem n x) i)
  have hy := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (tileRemainder_mem n y) i)
  have ex := congrFun (tileOrigin_add_remainder n x) i
  have ey := congrFun (tileOrigin_add_remainder n y) i
  rw [h, Pi.add_apply] at ex
  rw [Pi.add_apply] at ey
  unfold tileSide at hx hy
  rw [Pi.sub_apply, Finset.mem_Icc]
  omega

theorem norm_latticePoint (a : ℝ) (x : Site) :
    ‖latticePoint a x‖ = |a| * ‖latticePoint 1 x‖ := by
  have he : latticePoint a x = a • latticePoint 1 x := by
    funext i
    simp [latticePoint]
  rw [he, norm_smul, Real.norm_eq_abs]

theorem norm_tileIndex_le (a : Spacing) (x : Site) :
    1 + ‖latticePoint 1 (tileIndex (meshRadius a) x)‖ ≤ 16 * (1 + ‖latticePoint a.val x‖) := by
  have hb := tileIndex_norm_le _ (meshRadius_pos a) x
  have h : ‖latticePoint (meshRadius a : ℝ)⁻¹ x‖ ≤ 2 * ‖latticePoint a.val x‖ := by
    rw [norm_latticePoint, abs_of_nonneg (by positivity), norm_latticePoint a.val,
      abs_of_pos a.property, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (inv_meshRadius_le a) (norm_nonneg _)
  linarith

/-- One weight for arbitrary meshes and for the joint-distribution estimates. -/
def blockWeight (k : Site) : ℝ := 16^4 / (1 + ‖latticePoint 1 k‖)^4

theorem blockWeight_pos (k : Site) : 0 < blockWeight k := by unfold blockWeight; positivity

theorem summable_blockWeight : Summable blockWeight := by
  unfold blockWeight
  simpa only [div_eq_mul_inv, inv_pow] using
    summable_one_add_latticePoint_norm_pow_inv.mul_left ((16 : ℝ)^4)

theorem blockWeight_bound (a : Spacing) (x : Site) :
    (1 + ‖latticePoint a.val x‖)⁻¹ ^ 4 ≤ blockWeight (tileIndex (meshRadius a) x) := by
  rw [inv_pow, blockWeight, inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div, one_le_div (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (norm_tileIndex_le a x) 4

/-- The same seminorm controls every scalar component and every mesh. -/
def testSize : Seminorm ℝ RealTest :=
  (Finset.Iic (4,0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2

theorem continuous_testSize : Continuous testSize :=
  (schwartz_withSeminorms ℝ (Point 2) ℝ).continuous_finsetSup_seminorm _

theorem abs_sample_le (a : Spacing) (x : Site) (f : RealTest) :
    |f (latticePoint a.val x)| ≤ blockWeight (tileIndex (meshRadius a) x) * (2^4 * testSize f) := by
  let y := latticePoint a.val x
  have hs : (1 + ‖y‖)^4 * ‖f y‖ ≤ 2^4 * testSize f := by
    simpa [testSize] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl f y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (blockWeight_bound a x)
    (mul_nonneg (by positivity) (apply_nonneg testSize f)))
  rw [inv_pow, le_inv_mul_iff₀ (by positivity), ← Real.norm_eq_abs]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
