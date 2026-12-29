module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Hilbert

/-! Group averaging is contractive in every finite moment of
order at least one. Subtracting the mean costs at most a factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight
variable {p : ℝ≥0∞}

theorem regular_lp (h : regular hk) (ht : p ≠ ∞) : MemLp h.val p q.toMeasure := by
  obtain ⟨n,hn⟩ := exists_nat_gt p.toReal
  refine (regular_moment h n).mono_exponent ?_
  rw [← ENNReal.toReal_le_toReal ht (by simp),ENNReal.toReal_natCast]
  exact hn.le

theorem average_norm (hp : 1 ≤ p) (ht : p ≠ ∞) (h : regular hk) :
    ‖average hk h‖ ≤ lpNorm h.val p q.toMeasure := by
  change ‖(source hk).law h.val‖ ≤ _
  rw [law_integral]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← lpNorm_one_eq_integral_norm (Lp.memLp _).aestronglyMeasurable]
  exact ENNReal.toReal_mono (regular_lp hk h ht).ne
    (eLpNorm_le_eLpNorm_of_exponent_le hp)

omit [Nonempty A] in
theorem operator_lp (g : Γ) (f : Hilbert q) (p : ℝ≥0∞) :
    lpNorm (U.operator g f) p q.toMeasure = lpNorm f p q.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae (U.operator_ae g f)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (Lp.memLp f).aestronglyMeasurable (U.preserves g))

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem smul_lp (c : ℝ) (f : Hilbert q) (p : ℝ≥0∞) :
    lpNorm (c • f : Hilbert q) p q.toMeasure = ‖c‖ * lpNorm f p q.toMeasure := by
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul c f),toReal_eLpNorm,lpNorm_const_smul]
  rfl

variable [Fintype Γ]

theorem reynolds_bound (hp : 1 ≤ p) (ht : p ≠ ∞) (h : regular hk) :
    lpNorm (U.reynolds hk h).val p q.toMeasure ≤ lpNorm h.val p q.toMeasure := by
  let F (g : Γ) := (U.onTest hk g h).val
  have he : (⇑(∑ g, F g)) =ᵐ[q.toMeasure] ∑ g, ⇑(F g) := Lp.coeFn_finsetSum _ _
  have hb : lpNorm (∑ g, F g : Hilbert q) p q.toMeasure ≤
      ∑ g, lpNorm (F g) p q.toMeasure := by
    rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]
    exact lpNorm_sum_le (f := fun g => ⇑(F g)) (fun g _ => regular_lp hk (U.onTest hk g h) ht) hp
  rw [U.reynolds_apply,Submodule.coe_smul_of_tower,Submodule.coe_sum,smul_lp]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  simp only [F,U.onTest_apply,U.operator_lp,sum_const,card_univ,nsmul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity),inv_mul_cancel_left₀ (by positivity)]

variable {hk} (e : Estimates hk)

omit [Fintype Γ] in
theorem unit_norm (hp : 1 ≤ p) (ht : p ≠ ∞) :
    lpNorm (unitTest e).val p q.toMeasure = 1 := by
  have hc : ⇑(unitTest e).val =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
    simpa only [Set.indicator_univ] using!
      @indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _
        MeasurableSet.univ (measure_ne_top _ _) (1:ℝ)
  rw [← toReal_eLpNorm,eLpNorm_congr_ae hc,toReal_eLpNorm,
    lpNorm_const' (zero_lt_one.trans_le hp).ne' ht,norm_one,probReal_univ,Real.one_rpow,one_mul]

theorem lp_bound (hp : 1 ≤ p) (ht : p ≠ ∞) (h : regular hk) :
    lpNorm (U.I hk (U.C e h)).val p q.toMeasure ≤ 2 * lpNorm h.val p q.toMeasure := by
  rw [U.project,Submodule.coe_sub,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_sub ..),
    toReal_eLpNorm,two_mul]
  refine (lpNorm_sub_le (regular_lp hk (U.reynolds hk h) ht) hp).trans
    (add_le_add (U.reynolds_bound hk hp ht h) ?_)
  rw [Submodule.coe_smul_of_tower,smul_lp,unit_norm e hp ht,mul_one]
  exact average_norm hk hp ht h

theorem moment_bound (n : ℕ) (hn : 1 ≤ n) (h : regular hk) :
    Insertion.moment n (U.I hk (U.C e h)) ≤ 2 * Insertion.moment n h :=
  U.lp_bound e (by exact_mod_cast hn) (by simp) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end
