module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Chessboard
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement

/-! Uniformity in the homogeneous field for the chessboard step of
`centerstep/repeat.md`. A finite cover suffices on the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open Filter MeasureTheory LeeYang PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {F : Spin N → ℝ} {k : ℕ}

/-- Pointwise, along the sequence of dyadic tori. -/
def Homogeneous (β : ℝ) (F : Spin N → ℝ) (C : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
    Real.log (mean (Large.action β (dyadicProjection k)) (fun σ =>
      Real.exp (s * ∑ x, F (σ x)))) ≤ C * |s| ^ r * Fintype.card (DyadicTorus k)

private theorem compare (f : C(Spin N, ℝ)) (s t : ℝ) :
    mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (s * ∑ x, f (σ x))) ≤
      Real.exp (‖f‖ * |s-t| * Fintype.card (DyadicTorus k)) *
        mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (t * ∑ x, f (σ x))) := by
  rw [Large.Angle.mean_action, Large.Angle.mean_action, ← integral_const_mul]
  have hc : Continuous fun σ : DyadicTorus k → Spin N => Real.exp (t * ∑ x, f (σ x)) :=
    ((continuous_finsetSum _ fun i _ => f.continuous.comp (continuous_apply i)).const_mul t).rexp
  refine integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
    ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) (.of_forall fun σ => ?_)
  dsimp only
  rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← sub_mul, Finset.mul_sum]
  have hb (x : DyadicTorus k) : (s-t) * f (σ x) ≤ ‖f‖ * |s-t| := by
    rw [mul_comm]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (abs_nonneg _)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card _ : ℝ)]
    using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hb x)

private theorem large_field (f : C(Spin N, ℝ)) {s : ℝ} (hs : 1 ≤ |s|) :
    mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (s * ∑ x, f (σ x))) ≤
      Real.exp (‖f‖ * |s| ^ r * Fintype.card (DyadicTorus k)) := by
  have hb := compare (β := β) (k := k) f s 0
  simp only [Large.Angle.mean_action, zero_mul, Real.exp_zero, integral_const, probReal_univ,
    one_smul, mul_one, sub_zero] at hb
  rw [Large.Angle.mean_action]
  exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_one_le hs (by norm_num [r])) (norm_nonneg _)) (by positivity)))

/-- The bound holds for all real fields simultaneously at the price of an arbitrary
positive additive error per site. -/
theorem uniform_field (hF : Continuous F) {C : ℝ} (hC : 0 < C) (hp : Homogeneous β F C) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ s : ℝ,
      mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (s * ∑ x, F (σ x))) ≤
        Real.exp ((D * |s| ^ r + ε) * Fintype.card (DyadicTorus k)) := by
  let f : C(Spin N, ℝ) := ⟨F,hF⟩
  let D := C + ‖f‖
  refine ⟨D, by unfold D; positivity, fun ε hε => ?_⟩
  let U (t : ℝ) := {s : ℝ | ‖f‖ * |s - t| + C * |t| ^ r < D * |s| ^ r + ε}
  have hU (t : ℝ) : U t ∈ 𝓝 t := by
    have hpw : Continuous (fun s : ℝ => |s| ^ r) :=
      continuous_id.abs.rpow_const fun _ => Or.inr (by norm_num [r])
    apply (isOpen_lt (f := fun s : ℝ => ‖f‖ * |s - t| + C * |t| ^ r)
      (g := fun s => D * |s| ^ r + ε) (by fun_prop) (by fun_prop)).mem_nhds
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, mul_zero, zero_add]
    exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)) hε
  obtain ⟨T, hT, hcover⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).elim_nhds_subcover U
    (fun t _ => hU t)
  filter_upwards [eventually_all_finite T.finite_toSet |>.mpr
    fun t ht => hp t (abs_le.mpr (hT t ht))] with k hk s
  by_cases hs : |s| ≤ 1
  · obtain ⟨t, ht, hst⟩ := Set.mem_iUnion₂.mp (hcover (abs_le.mp hs))
    have hi := hk t ht
    have hpos : 0 < mean (Large.action β (dyadicProjection k))
        (fun σ => Real.exp (t * ∑ x, F (σ x))) := by
      rw [Large.Angle.mean_action]
      exact integral_exp_pos ((((continuous_finsetSum _ fun i _ =>
        hF.comp (continuous_apply i)).const_mul t).rexp).integrable_of_hasCompactSupport
          (.of_compactSpace _))
    refine (compare f s t).trans ((mul_le_mul_of_nonneg_left
      ((Real.log_le_iff_le_exp hpos).mp hi) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hst) (by positivity)
  · refine (large_field f (le_of_not_ge hs)).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (by positivity)).trans (le_add_of_nonneg_right hε.le))
      (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
