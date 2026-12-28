module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Pole

/-! There is no incoming dilation charge at infinity. For the two magnetic
poles this follows directly from the inverse sixth power in the three-point
function and boundedness of its angular tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT
open StressTensor.Charge (Window shell e)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {χ : ℝ → ℝ} {f F : Point 2 → ℝ} {j : ℕ}

/-- Every entry of the traceless angular projector is uniformly bounded,
including the convention at a vanishing direction. -/
theorem polarization_bound (u x y : Point 2) (a b : Fin 3) :
    |threePointPolarization u x y a b| ≤ 2 := by
  let v := inversion (x-u) - inversion (y-u)
  have hv (i : Fin 3) : |v i| ≤ radius v := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (UniqueCFT.norm_le_euclidean_radius _)
  have h : |(radius v ^ 2)⁻¹ * (v a * v b)| ≤ 1 := by
    by_cases h0 : v = 0
    · simp [h0]
    have hp := Geometry.radius_pos h0
    rw [abs_mul, abs_of_pos (by positivity : 0 < (radius v ^ 2)⁻¹), abs_mul,
      inv_mul_le_iff₀ (by positivity), mul_one, sq]
    exact mul_le_mul (hv a) (hv b) (abs_nonneg _) hp.le
  change |(radius v ^ 2)⁻¹ * (v a * v b) - (1/3:ℝ) * (1:Tensor) a b| ≤ 2
  refine (abs_sub _ _).trans ?_
  refine (add_le_add h (show |(1/3:ℝ) * (1:Tensor) a b| ≤ 1 from ?_)).trans
    (by norm_num)
  rw [Matrix.one_apply]
  split <;> norm_num

namespace Pole

private theorem angular_bound (w : Window Δ χ f F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ tsupport (shell χ), ∀ x : Point 2,
      |∑ a, ∑ b, shell χ u a b * threePointPolarization x 0 e a b| ≤ D := by
  let Z := fun u => ∑ a, ∑ b, |shell χ u a b| * 2
  have hc (a b : Fin 3) : Continuous (fun u => shell χ u a b) := by
    have h : Continuous (fun u => deriv χ (radius u ^ 2)) :=
      (w.smooth.continuous_deriv (by simp)).comp (Geometry.continuous_radius.pow 2)
    exact (continuous_const.mul h).mul ((continuous_apply a).mul (continuous_apply b))
  have hZ : Continuous Z := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => (hc a b).abs.mul continuous_const
  obtain ⟨D, hD⟩ := w.shell_compact.isCompact.exists_bound_of_continuousOn hZ.continuousOn
  refine ⟨|D|, abs_nonneg _, fun u hu x => ?_⟩
  refine le_trans (b := Z u) ?_
    ((le_abs_self _).trans ((hD u hu).trans (le_abs_self _)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (polarization_bound _ _ _ _ _) (abs_nonneg _)

private theorem denominator {t d : ℝ} (ht : 0 < t) (hd : t < d) {u : Point 2}
    (hu : 2*d ≤ ‖u‖) :
    |(t⁻¹)^3| * |1 / (radius (t⁻¹ • u) ^ 3 * radius (t⁻¹ • u-e) ^ 3)| ≤
      t^3 / (d^3 * d^3) := by
  have hpos := ht.trans hd
  have hv : d ≤ radius u :=
    (show d ≤ ‖u‖ by linarith).trans (UniqueCFT.norm_le_euclidean_radius _)
  have hv' : d ≤ radius (u - t • e) := by
    have he : ‖t • e‖ ≤ t := by
      rw [norm_smul_of_nonneg ht.le]
      exact mul_le_of_le_one_right ht.le
        ((UniqueCFT.norm_le_euclidean_radius _).trans_eq unit_radius)
    exact (show d ≤ ‖u - t • e‖ by linarith [norm_le_norm_sub_add u (t • e)]).trans
      (UniqueCFT.norm_le_euclidean_radius _)
  have he : t⁻¹ • u - e = t⁻¹ • (u - t • e) := by
    rw [smul_sub, inv_smul_smul₀ ht.ne']
  have ha := hpos.trans_le hv
  have hb := hpos.trans_le hv'
  rw [he, Geometry.radius_smul (by positivity : 0 ≤ t⁻¹), Geometry.radius_smul
    (by positivity : 0 ≤ t⁻¹), abs_of_pos (by positivity), abs_of_pos (by positivity)]
  refine le_trans (b := t^3 / (radius u ^ 3 * radius (u-t • e) ^ 3)) ?_ ?_
  · apply le_of_eq
    field_simp
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (pow_le_pow_left₀ hpos.le hv _) (pow_le_pow_left₀ hpos.le hv' _)
      (by positivity) (by positivity))

private theorem outer_tendsto (hg : G.IsConservedTraceless) (ht : HasStressThreePoint G Δ)
    (w : Window Δ χ f F) (p q : Fin 2) :
    Tendsto (fun t : ℝ => reading G (colors p q) centers χ t⁻¹) (𝓝[>] 0) (𝓝 0) := by
  let S := tsupport (shell χ)
  have hS : IsCompact S := w.shell_compact.isCompact
  obtain ⟨d, hd, hu⟩ := hS.exists_forall_le' (continuous_norm.div_const (2:ℝ)).continuousOn
    fun u h => div_pos (norm_pos_iff.mpr (w.shell_ne h)) (by norm_num)
  obtain ⟨D, hD, hbound⟩ := angular_bound w
  let c := coefficient Δ p q
  let M (t : ℝ) := t^3 / (d^3 * d^3) * |c| * D
  have hl : Tendsto (fun t => volume.real S * M t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t => volume.real S * M t) := by unfold M; fun_prop
    simpa [M] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply squeeze_zero_norm' _ hl
  filter_upwards [self_mem_nhdsWithin, outer_separated w,
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with t hp hs htd
  change 0 < t at hp
  have hi : Integrable (S.indicator (fun _ => M t)) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  unfold reading
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun u => ?_)).trans_eq ?_
  · by_cases h : u ∈ S
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs, shell_pair hg ht p q (hs u h)]
      simp only [abs_mul]
      rw [← mul_assoc, ← mul_assoc, mul_right_comm _ |c|]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (denominator hp htd ?_)
        (abs_nonneg _)) (hbound u h _) (abs_nonneg _) (by positivity)
      linarith [hu u h]
    simp [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport
      (show u ∉ tsupport (shell χ) from h)]
  rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul]

/-- The two centered dilations and the radial translation at the second
point sum to zero for every common isolating radius. -/
theorem global_dilation (hg : G.IsConformal (fun _ => Δ)) (ht : HasStressThreePoint G Δ)
    (h : Apart j centers) (p q : Fin 2) :
    dilation G (colors p q) 0 j centers + dilation G (colors p q) 1 j centers +
      translation G (colors p q) 1 0 j centers = 0 := by
  obtain ⟨χ, f, F, w⟩ := StressTensor.Charge.exists_window Δ
  exact tendsto_nhds_unique tendsto_const_nhds
    ((outer_tendsto hg.stress ht w p q).congr' (outer_reading hg h w p q))

end Pole

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
