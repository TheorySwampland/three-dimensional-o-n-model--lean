module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Gauge

/-! # Local bounds for the coefficients of the rigid-motion chain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem dot_bound (u v : Point 2) : |u ⬝ᵥ v| ≤ 3 * ‖u‖ * ‖v‖ := by
  rw [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ‖u‖ * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (coord u i) (coord v i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem triple_bound (u v w : Point 2) : |u ⬝ᵥ (v ⨯₃ w)| ≤ 6 * ‖u‖ * ‖v‖ * ‖w‖ := by
  refine (dot_bound _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (cross_bound v w) (by positivity : 0 ≤ 3 * ‖u‖)).trans_eq
    (by ring)

variable {r D : ℝ} {o z x y t : Point 2} {X : Motion}

theorem price (hr : 0 ≤ r) (x : Point 2) (b : Label) :
    r * ‖(globalProbe x b).1‖ ≤ cost r b := cost_probe hr b

private theorem first_translation_bound (hX : Gauge o r D X)
    (hz : ‖z - o‖ ≤ r) (hx : ‖x - o‖ ≤ r) (b c : Label) (y : Point 2) :
    |(globalProbe y c).1 ⬝ᵥ (velocity X z ⨯₃ arm z (globalProbe x b))| ≤
      72 * D * cost r b * cost r c := by
  have hr := (norm_nonneg _).trans hz
  have hD := hX.nonneg
  have hb := cost_nonneg hr b
  calc
    _ ≤ 6 * ‖(globalProbe y c).1‖ * ‖velocity X z‖ * ‖arm z (globalProbe x b)‖ :=
      triple_bound _ _ _
    _ ≤ 6 * ‖(globalProbe y c).1‖ * (3 * D * r) * (4 * cost r b) := by
      gcongr
      · exact hX.at_site hz
      · exact moment_cost hz hx b
    _ = 72 * D * cost r b * (r * ‖(globalProbe y c).1‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price hr y c) (by positivity)

theorem Gauge.first_bound (hX : Gauge o r D X)
    (hz : ‖z - o‖ ≤ r) (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (b c : Label) :
    |first z X (globalProbe x b) (globalProbe y c)| ≤ 168 * D * cost r b * cost r c := by
  have hr := (norm_nonneg _).trans hz
  have hD := hX.nonneg
  have hb := cost_nonneg hr b
  have hc := cost_nonneg hr c
  have h : |X.2 ⬝ᵥ (arm z (globalProbe x b) ⨯₃ arm z (globalProbe y c))| ≤
      96 * D * cost r b * cost r c := by
    refine (triple_bound _ _ _).trans ?_
    calc
      _ ≤ 6 * D * (4 * cost r b) * (4 * cost r c) := by
        gcongr
        · exact hX.1
        · exact moment_cost hz hx b
        · exact moment_cost hz hy c
      _ = _ := by ring
  unfold first
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (add_le_add h (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (first_translation_bound hX hz hx b c y)
      (first_translation_bound hX hz hy c b x))) (by norm_num))).trans_eq ?_
  ring

theorem polar_bound (u b p : Point 2) : ‖polar u b p‖ ≤ 3 * ‖u‖ * ‖b‖ * ‖p‖ := by
  unfold polar
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hp (v w : Point 2) : ‖(v ⬝ᵥ p) • w‖ ≤ 3 * ‖v‖ * ‖p‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (dot_bound _ _) (norm_nonneg _)
  have hs := (norm_add_le _ _).trans (add_le_add (hp b u) (hp u b))
  calc
    _ ≤ 3 * ‖u‖ * ‖b‖ / 2 * ‖p‖ +
        1 / 4 * (3 * ‖b‖ * ‖p‖ * ‖u‖ + 3 * ‖u‖ * ‖p‖ * ‖b‖) := by
      gcongr
      exact dot_bound _ _
    _ = _ := by ring

private theorem polar_cost (hX : Gauge o r D X)
    {u : Point 2} (hu : ‖u‖ ≤ 2 * r) (t : Point 2) (d : Label) :
    ‖polar u X.2 (globalProbe t d).1‖ ≤ 6 * D * cost r d := by
  have hD := hX.nonneg
  have hr : 0 ≤ r := by linarith [norm_nonneg u]
  refine (polar_bound _ _ _).trans ?_
  calc
    _ ≤ 3 * (2 * r) * D * ‖(globalProbe t d).1‖ := by gcongr; exact hX.1
    _ = 6 * D * (r * ‖(globalProbe t d).1‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price hr t d) (by positivity)

private theorem angular_part (hX : Gauge o r D X)
    {m u : Point 2} (hm : ‖m - o‖ ≤ r) (hu : ‖u‖ ≤ 2 * r)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (t : Point 2) (b c d : Label) :
    |(arm m (globalProbe x b) ⨯₃ arm m (globalProbe y c)) ⬝ᵥ polar u X.2 (globalProbe t d).1|
      ≤ 576 * D * cost r b * cost r c * cost r d := by
  rw [dotProduct_comm]
  have hr := (norm_nonneg _).trans hm
  have hD := hX.nonneg
  have hb := cost_nonneg hr b
  have hc := cost_nonneg hr c
  have hd := cost_nonneg hr d
  refine (triple_bound _ _ _).trans ?_
  calc
    _ ≤ 6 * (6 * D * cost r d) * (4 * cost r b) * (4 * cost r c) := by
      gcongr
      · exact polar_cost hX hu _ _
      · exact moment_cost hm hx _
      · exact moment_cost hm hy _
    _ = _ := by ring

theorem Gauge.angular_bound (hX : Gauge o r D X)
    {m u : Point 2} (hm : ‖m - o‖ ≤ r) (hu : ‖u‖ ≤ 2 * r)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (ht : ‖t - o‖ ≤ r) (b c d : Label) :
    |angular m u X.2 (globalProbe x b) (globalProbe y c) (globalProbe t d)|
      ≤ 1728 * D * cost r b * cost r c * cost r d := by
  unfold angular
  have h {s v : Point 2} := angular_part (x := s) (y := v) hX hm hu
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h hx hy t b c d) (h hy ht x c d b))) (h ht hx y d b c)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
