module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Weight

/-! The correlations of the time bonds in a homogeneous field are summable, and
the contact term minus their sum is at least the stiffness in that field. Both
statements pass from the periodic prisms to the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (wedge contact prismMap)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldLaw total)
open Slab (act torusKernel torusKernel_nonneg currentMean contactMean later later_eq reach Plate
  abs_currentMean_le weighted_sum_le lift_mem_box map_lift lift reach_step reach_nonneg
  fieldStiffness prismCovering fieldCurvature_eq eventually_fieldCurvature_ge)
open Twist (link continuous_link)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h r : ℝ}


/-- The prisms with equal periods. -/
abbrev cubes : FixedCenter.Large.Covering := prismCovering (fun m => m) fun _ => le_rfl

theorem tendsto_currentMean (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (x : Site) :
    Tendsto (fun m => β^2 * currentMean (N := N) i j β h (FixedCenter.Large.side m)
      (FixedCenter.Large.side m) (prismMap (FixedCenter.Large.side m) (FixedCenter.Large.side m) x))
        atTop (𝓝 (fieldCorr β i j h x)) := by
  have hF : Continuous fun σ : SpinConfiguration N => link β (basicRotation i j) (0, true) 0 σ *
      link β (basicRotation i j) (0, true) x σ :=
    (continuous_link _ _ _ _).mul (continuous_link _ _ _ _)
  refine (tendsto_field_integral (i := i) h2 hβ hh (ExternalField.covering_injOn cubes) hF).congr
    fun m => ?_
  let p := prismMap (FixedCenter.Large.side m) (FixedCenter.Large.side m)
  change (∫ σ, _ ∂(periodLaw p (fieldLaw β p i h)).toMeasure) = _
  rw [integral_periodLaw _ _ hF, currentMean, mean_act_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [link_basic, extendPeriod]
  rw [later_map, ← map_zero (prismMap _ _), later_map]
  ring

theorem tendsto_contactMean (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) :
    Tendsto (fun m => contactMean (N := N) i j β h (FixedCenter.Large.side m)
      (FixedCenter.Large.side m)) atTop
        (𝓝 (∫ σ, contact i j (σ 0) (σ (Pi.single 0 1)) ∂(fieldPhase β i h).toMeasure)) := by
  have hc (x : Site) (k : Fin N) : Continuous fun σ : SpinConfiguration N => (σ x).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hF : Continuous fun σ : SpinConfiguration N => contact i j (σ 0) (σ (Pi.single 0 1)) :=
    ((hc _ _).mul (hc _ _)).add ((hc _ _).mul (hc _ _))
  refine (tendsto_field_integral (i := i) h2 hβ hh (ExternalField.covering_injOn cubes) hF).congr
    fun m => ?_
  let p := prismMap (FixedCenter.Large.side m) (FixedCenter.Large.side m)
  change (∫ σ, _ ∂(periodLaw p (fieldLaw β p i h)).toMeasure) = _
  rw [integral_periodLaw _ _ hF, contactMean, mean_act_eq]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [extendPeriod]
  rw [← map_zero (prismMap _ _), later_map, zero_add]

/-- A rate of decay which the field admits. -/
theorem exists_rate (hβ : 0 < β) (hh : 0 < h) : ∃ r : ℝ, 0 < r ∧ 12 * (β * (Real.exp r - 1)) ≤ h := by
  refine ⟨Real.log (1 + h / (12 * β)), Real.log_pos (lt_add_of_pos_right _ (by positivity)), ?_⟩
  rw [Real.exp_log (by positivity), add_sub_cancel_left]
  exact le_of_eq (by field_simp)

theorem summable_fieldCorr (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j) :
    Summable (fieldCorr β i j h) := by
  classical
  obtain ⟨r, hr, hs⟩ := exists_rate hβ hh
  let B := (2 + 2 * Real.exp r) * (2 / h)
  refine Summable.of_abs (summable_of_sum_le (c := β^2 * B) (fun x => abs_nonneg _) fun F => ?_)
  refine le_of_tendsto (tendsto_finsetSum F fun x _ =>
    (tendsto_currentMean (i := i) (j := j) h2 hβ hh x).abs) ?_
  filter_upwards [ExternalField.covering_injOn cubes F] with m hm
  let p := prismMap (FixedCenter.Large.side m) (FixedCenter.Large.side m)
  let c := currentMean (N := N) i j β h (FixedCenter.Large.side m) (FixedCenter.Large.side m)
  have h1 : ∑ x ∈ F, |β^2 * c (p x)| = β^2 * ∑ z ∈ F.image p, |c z| := by
    rw [Finset.sum_image (show Set.InjOn p (F : Set Site) from hm), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
  refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun z _ _ => abs_nonneg _).trans (le_trans (Finset.sum_le_sum fun z _ => ?_)
      (weighted_current_le (N := N) hij hβ.le hh hr.le hs))
  exact le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hr.le (reach_nonneg z)))

/-- The stiffness in the field against the static sum of the current correlations. -/
theorem fieldStiffness_le_static (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j) :
    fieldStiffness β i j h ≤
      β * ∫ σ, contact i j (σ 0) (σ (Pi.single 0 1)) ∂(fieldPhase β i h).toMeasure -
        ∑' z, fieldCorr β i j h z := by
  obtain ⟨r, hr, hs⟩ := exists_rate hβ hh
  let B := (2 + 2 * Real.exp r) * (2 / h)
  let c := ∫ σ, contact i j (σ 0) (σ (Pi.single 0 1)) ∂(fieldPhase β i h).toMeasure
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 (R : ℕ) : fieldStiffness β i j h - ε ≤
      β * c - (∑ x ∈ box R, fieldCorr β i j h x - β^2 * (Real.exp (-(r * R)) * B)) := by
    refine ge_of_tendsto (((tendsto_contactMean (i := i) (j := j) h2 hβ hh).const_mul β).sub
      ((tendsto_finsetSum (box R) fun x _ =>
        tendsto_currentMean (i := i) (j := j) h2 hβ hh x).sub_const _)) ?_
    filter_upwards [ExternalField.covering_injOn cubes (box R),
      eventually_fieldCurvature_ge (N := N) (i := i) (j := j) h2 hij hβ hh (fun m => m)
        (fun _ => le_rfl) hε] with m hm hge
    let l := FixedCenter.Large.side m
    have hl : (0:ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
    rw [fieldCurvature_eq, mul_div_cancel_left₀ _ (by positivity)] at hge
    have h5 := mul_le_mul_of_nonneg_left (sum_current_ge (N := N) (L := l) (M := l) hij hβ.le hh
      hr.le hs R hm) (sq_nonneg β)
    rw [mul_sub, Finset.mul_sum] at h5
    exact hge.trans (sub_le_sub_left h5 _)
  have hb : Tendsto (fun R : ℕ => box R) atTop atTop := tendsto_atTop.mpr eventually_subset_box
  have h3 : Tendsto (fun R : ℕ => Real.exp (-(r * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have h4 := ge_of_tendsto' (((summable_fieldCorr h2 hβ hh hij).hasSum.comp hb).sub
    ((h3.mul_const B).const_mul (β^2)) |>.const_sub (β * c)) h1
  rw [zero_mul, mul_zero, sub_zero] at h4
  linarith only [h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
