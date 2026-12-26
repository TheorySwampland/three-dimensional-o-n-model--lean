module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Upper
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Field

/-! The homogeneous-field step of `response/entropy.md`. For each prescribed
scale a finite set of fields suffices to dominate every field by the same
quadratic envelope. This permits a volume threshold depending on the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band

open Filter MeasureTheory LeeYang PhaseDiagram
open Five.Harmonic (moment moment_pos moment_zero)
open LayerBridge.Capacity (mean_mono mean_const_mul)
open scoped Topology

variable {N : ℕ+} {β A τ : ℝ} {F : Spin N → ℝ} {k : ℕ}

def Homogeneous (β : ℝ) (F : Spin N → ℝ) (C : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 → ∀ᶠ k in atTop,
    Real.log (moment β F u k) ≤ C * |u| ^ r * Fintype.card (DyadicTorus k)

def price (τ s : ℝ) := τ ^ r + s ^ 2 / τ ^ (2-r)

theorem price_pos (hτ : 0 < τ) (s : ℝ) : 0 < price τ s := by unfold price; positivity

theorem price_ge (hτ : 0 < τ) (s : ℝ) : |s| ^ r ≤ price τ s := by
  unfold price
  rcases le_total |s| τ with h | h
  · exact (Real.rpow_le_rpow (abs_nonneg _) h (by norm_num [r])).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le h
    (by norm_num [r] : 0 ≤ 2-r)) (by positivity : 0 ≤ |s| ^ r)).trans_eq ?_
  rw [← Real.rpow_add (hτ.trans_le h), add_sub_cancel, Real.rpow_two, sq_abs]

private theorem transfer (f : C(Spin N, ℝ)) {u : ℝ} (s : ℝ)
    (hm : Real.log (moment β f u k) ≤ A * Fintype.card (DyadicTorus k)) :
    moment β f s k ≤ Real.exp ((‖f‖ * |s-u| + A) * Fintype.card (DyadicTorus k)) := by
  rw [add_mul, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Real.log_le_iff_le_exp (moment_pos f.continuous _ _ _)).mp hm) (Real.exp_pos _).le)
  have hc (a : ℝ) : Continuous (fun σ : DyadicTorus k → Spin N => Real.exp (a * ∑ i, f (σ i))) :=
    ((continuous_finsetSum _ fun i _ => f.continuous.comp (continuous_apply i)).const_mul _).rexp
  rw [moment, moment, ← mean_const_mul]
  refine mean_mono (Large.Angle.continuous_action _ _) (hc s) ((hc u).const_mul _) fun σ => ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← sub_mul, Finset.mul_sum]
  have he (i : DyadicTorus k) : (s-u) * f (σ i) ≤ ‖f‖ * |s-u| := by
    rw [mul_comm]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (abs_nonneg _)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card _ : ℝ)]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

/-- A common quadratic majorant for all real fields, including those outside
the interval of the pressure hypothesis. -/
theorem uniform_price (hF : Continuous F) (hA : 0 < A) (hp : Homogeneous β F A) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ k in atTop, ∀ s : ℝ,
      moment β F s k ≤ Real.exp (C * price τ s * Fintype.card (DyadicTorus k)) := by
  let f : C(Spin N, ℝ) := ⟨F,hF⟩
  let C := A + ‖f‖ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc, fun τ hτ => ?_⟩
  let U (u : ℝ) := {s : ℝ | ‖f‖ * |s-u| + A * |u| ^ r < C * price τ s}
  have hu (u : ℝ) : U u ∈ 𝓝 u := by
    apply (isOpen_lt (f := fun s : ℝ => ‖f‖ * |s-u| + A * |u| ^ r)
      (g := fun s : ℝ => C * price τ s) (by fun_prop) (by unfold price; fun_prop)).mem_nhds
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left (price_ge hτ u) hA.le).trans_lt
      (mul_lt_mul_of_pos_right (by unfold C; linarith only [norm_nonneg f]) (price_pos hτ u))
  obtain ⟨T,hT,hcover⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).elim_nhds_subcover U
    (fun u _ => hu u)
  filter_upwards [eventually_all_finite T.finite_toSet |>.mpr
    fun u hu => hp u (abs_le.mpr (hT u hu))] with k hk s
  by_cases hs : |s| ≤ 1
  · obtain ⟨u,ht,he⟩ := Set.mem_iUnion₂.mp (hcover (abs_le.mp hs))
    exact (transfer f s (hk u ht)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_of_lt he) (by positivity)))
  · have hz : Real.log (moment β f 0 k) ≤ 0 * Fintype.card (DyadicTorus k) := by
      rw [moment_zero, Real.log_one, zero_mul]
    refine (transfer f s hz).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_
      (by positivity)))
    rw [sub_zero, add_zero]
    exact mul_le_mul (by unfold C; linarith only [hA])
      ((Real.self_le_rpow_of_one_le (le_of_not_ge hs) (by norm_num [r])).trans (price_ge hτ s))
      (abs_nonneg _) hc.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band
end
