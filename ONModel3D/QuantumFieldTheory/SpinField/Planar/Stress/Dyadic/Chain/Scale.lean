module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Size

/-! # Estimates with one and with zero angular factors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

variable {r D : ℝ} {o z x y t m u : Point 2} {X : Motion}

private theorem vertex_size (a w p q : Point 2) :
    |vertex a w p q| ≤ 18 * ‖a‖ * ‖w‖ * ‖p‖ * ‖q‖ := by
  have h (v v' : Point 2) : |(v ⬝ᵥ w) * (v' ⬝ᵥ a)| ≤
      (3 * ‖v‖ * ‖w‖) * (3 * ‖v'‖ * ‖a‖) := by
    rw [abs_mul]
    exact mul_le_mul (dot_bound _ _) (dot_bound _ _) (abs_nonneg _) (by positivity)
  exact (abs_sub _ _).trans ((add_le_add (h p q) (h q p)).trans_eq (by ring))

private theorem axial_part (hX : Gauge o r D X)
    (hm : ‖m - o‖ ≤ r) (hu : ‖u‖ ≤ 2 * r)
    (hx : ‖x - o‖ ≤ r) (y t : Point 2) (b c d : Label) :
    |vertex (arm m (globalProbe x b)) (velocity X m ⨯₃ u)
      (globalProbe y c).1 (globalProbe t d).1|
      ≤ 864 * D * cost r b * cost r c * cost r d := by
  have hr := (norm_nonneg _).trans hm
  have hD := hX.nonneg
  have hb := cost_nonneg hr b
  have hc := cost_nonneg hr c
  have hw : ‖velocity X m ⨯₃ u‖ ≤ 12 * D * r ^ 2 := by
    refine (cross_bound _ _).trans ?_
    calc
      _ ≤ 2 * (3 * D * r) * (2 * r) := by gcongr; exact hX.at_site hm
      _ = _ := by ring
  refine (vertex_size _ _ _ _).trans ?_
  calc
    _ ≤ 18 * (4 * cost r b) * (12 * D * r ^ 2) *
        ‖(globalProbe y c).1‖ * ‖(globalProbe t d).1‖ := by
      gcongr
      exact moment_cost hm hx b
    _ = 864 * D * cost r b * (r * ‖(globalProbe y c).1‖) *
        (r * ‖(globalProbe t d).1‖) := by ring
    _ ≤ _ := by
      gcongr
      · exact price hr y c
      · exact price hr t d

theorem Gauge.axial_bound (hX : Gauge o r D X)
    (hm : ‖m - o‖ ≤ r) (hu : ‖u‖ ≤ 2 * r)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (ht : ‖t - o‖ ≤ r) (b c d : Label) :
    |axial m (velocity X m ⨯₃ u) (globalProbe x b) (globalProbe y c) (globalProbe t d)|
      ≤ 648 * D * cost r b * cost r c * cost r d := by
  have h {v : Point 2} := axial_part (x := v) hX hm hu
  unfold axial
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h hx y t b c d) (h hy t x c d b))) (h ht x y d b c)).trans_eq (by ring))

theorem volume_cost (hr : 0 ≤ r) (x y t : Point 2) (b c d : Label) :
    r ^ 3 * |triVolume (globalProbe x b) (globalProbe y c) (globalProbe t d)| ≤
      6 * cost r b * cost r c * cost r d := by
  have hb := cost_nonneg hr b
  have hc := cost_nonneg hr c
  refine (mul_le_mul_of_nonneg_left (triple_bound _ _ _) (by positivity : 0 ≤ r ^ 3)).trans ?_
  calc
    _ = 6 * (r * ‖(globalProbe x b).1‖) * (r * ‖(globalProbe y c).1‖) *
        (r * ‖(globalProbe t d).1‖) := by ring
    _ ≤ _ := by
      gcongr
      · exact price hr x b
      · exact price hr y c
      · exact price hr t d

private theorem correction_bound (hX : Gauge o r D X) (hu : ‖u‖ ≤ 2 * r) :
    |(u ⬝ᵥ u) * (u ⬝ᵥ X.2) / 12| ≤ 6 * D * r ^ 3 := by
  have hr : 0 ≤ r := by linarith [norm_nonneg u]
  have hD := hX.nonneg
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr ?_
  refine (mul_le_mul (dot_bound _ _) (dot_bound _ _) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ 3 * (2 * r) * (2 * r) * (3 * (2 * r) * D) := by gcongr; exact hX.1
    _ = _ := by ring

theorem center_site (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) :
    ‖center x y - o‖ ≤ r := by
  have he : center x y - o = (1 / 2 : ℝ) • ((x - o) + (y - o)) := by
    unfold center
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [norm_add_le (x - o) (y - o)]

theorem Gauge.second_bound (hX : Gauge o r D X)
    {v w : Point 2} (hv : ‖v - o‖ ≤ r) (hw : ‖w - o‖ ≤ r)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (ht : ‖t - o‖ ≤ r) (b c d : Label) :
    |second v w X (globalProbe x b) (globalProbe y c) (globalProbe t d)|
      ≤ 2412 * D * cost r b * cost r c * cost r d := by
  have hr := (norm_nonneg _).trans hx
  have hD := hX.nonneg
  have hm := center_site hv hw
  have hu := dist_bound hw hv
  have hc := mul_le_mul_of_nonneg_left (volume_cost hr x y t b c d) (by positivity : 0 ≤ 6 * D)
  dsimp only [second]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hX.angular_bound hm hu hx hy ht b c d) (hX.axial_bound hm hu hx hy ht b c d)))
    (mul_le_mul_of_nonneg_right (correction_bound hX hu) (abs_nonneg _))).trans ?_
  linarith only [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
