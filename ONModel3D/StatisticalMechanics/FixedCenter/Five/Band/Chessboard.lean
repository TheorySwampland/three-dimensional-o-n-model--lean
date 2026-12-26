module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Label
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Limit

/-! The chessboard bound of `centerstep/repeat.md`. Spread each one-site potential
equally over the six incident half-edges before applying the vertex descent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open MeasureTheory PhaseDiagram LeeYang Moderate.Domination StatMech.FrontierA
open scoped InnerProductSpace

variable {N : ℕ+} {k : ℕ} {β : ℝ} {B : Type}

private def feature (β : ℝ) (W : B → C(Spin N, ℝ)) (b : B) (x : Spin N) (g : Fin N → ℝ) : ℝ :=
  Real.exp (W b x / 6) * wave (√β • x.val) g

private theorem feature_enveloped [Finite B] (β : ℝ) (W : B → C(Spin N, ℝ)) :
    ∃ D, Enveloped (noise N) (feature β W) D := by
  refine exists_envelope (φ := feature β W) (fun b => ?_) (fun b => ?_) id
  · have h : Continuous (Function.uncurry (feature β W b)) :=
      ((((W b).continuous.comp continuous_fst).div_const 6).rexp).mul
        (continuous_wave.comp (f := fun z : Spin N × (Fin N → ℝ) => (√β • z.1.val, z.2))
          (((continuous_subtypeVal.comp continuous_fst).const_smul √β).prodMk continuous_snd))
    exact h.measurable
  · refine ⟨fun g => Real.exp (‖W b‖ / 6) * tower √β g,
      ((continuous_tower _).const_mul _).measurable, (memLp_tower _).const_mul _, fun x g => ?_⟩
    rw [feature, abs_of_pos (mul_pos (Real.exp_pos _) (wave_pos _ _))]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (wave_le ?_ g) (wave_pos _ _).le (Real.exp_pos _).le
    · exact div_le_div_of_nonneg_right ((le_abs_self _).trans ((W b).norm_coe_le_norm x))
        (by norm_num)
    · simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg β)]

private theorem feature_kernel (hβ : 0 ≤ β) (W : B → C(Spin N, ℝ)) (b c : B) (x y : Spin N) :
    kernel (noise N) (feature β W) b c x y =
      Real.exp (W b x / 6 + W c y / 6) * link β x y := by
  have he (g : Fin N → ℝ) : feature β W b x g * feature β W c y g =
      Real.exp (W b x / 6 + W c y / 6) * (wave (√β • x.val) g * wave (√β • y.val) g) := by
    rw [Real.exp_add, feature, feature]
    ring
  simp only [kernel, he]
  rw [integral_const_mul, integral_wave, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, Real.mul_self_sqrt hβ, link]

private theorem incidence (f : DyadicTorus k → ℝ) :
    ∑ e, (f (ends k (e, false)) / 6 + f (ends k (e, true)) / 6) = ∑ x, f x := by
  have h (i : Fin 3) : (∑ x : DyadicTorus k, f (x + isingTorusStep i)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (isingTorusStep i)) f
  rw [Fintype.sum_prod_type_right]
  simp only [ends_false, ends_true, Finset.sum_add_distrib, ← Finset.sum_div, h,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem mean_eq_table (hβ : 0 ≤ β) (W : B → C(Spin N, ℝ)) (u : DyadicTorus k → B) :
    mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (∑ x, W (u x) (σ x))) =
      total (noise N) (feature β W) (fun _ => 1) (ends k) (sphereLaw N) (u ∘ ends k) /
        partition (Large.action (N := N) β (dyadicProjection k)) := by
  rw [mean, total]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [bond, Function.comp_apply, feature_kernel hβ, Finset.prod_mul_distrib,
    Finset.prod_const_one, mul_one, ← Real.exp_sum, exp_action]
  rw [incidence (fun x => W (u x) (σ x))]

/-- A table of one-site potentials is bounded by a homogeneous table of one
of its entries. Subtracting each homogeneous pressure gives the usual chessboard
inequality. -/
theorem chessboard (hβ : 0 ≤ β) (W : DyadicTorus k → C(Spin N, ℝ)) :
    ∃ i, mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (∑ x, W x (σ x))) ≤
      mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (∑ x, W i (σ x))) := by
  obtain ⟨D, hD⟩ := feature_enveloped β W
  obtain ⟨i, hi⟩ := exists_constant hD (sphereLaw N) (id : DyadicTorus k → DyadicTorus k)
  refine ⟨i, ?_⟩
  refine (mean_eq_table hβ W id).trans_le (le_trans ?_ (mean_eq_table hβ W (fun _ => i)).symm.le)
  exact div_le_div_of_nonneg_right hi (LeeYang.partition_pos (Large.Angle.continuous_action _ _)).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
