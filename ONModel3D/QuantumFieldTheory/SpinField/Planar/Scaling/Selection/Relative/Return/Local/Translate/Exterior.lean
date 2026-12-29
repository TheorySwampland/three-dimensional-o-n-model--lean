module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Tactic.Positivity

/-! Replacing the letters of a fixed box gives a regular test
measurable with respect to the true exterior of that box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion (moment moment_nonneg)
open LocalTest (regular restrictTest Strong regular_moment)
open scoped ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

theorem restrict_strong (e : Estimates hk) (f : regular hk) :
    Strong hk (fun n => restrictTest e (cubes.box n) f) f := by
  intro p hp
  let u := fun n => restrictTest e (cubes.box n) f
  let D := moment (2*p) f + moment (2*p) f
  have hm (n : ℕ) : moment (2*p) (u n - f) ≤ D := by
    have hu : moment (2*p) (u n) ≤ moment (2*p) f :=
      LocalTest.local_lp hk (cubes.box n) (2*p) (by omega) (regular_moment f _)
    have hs := lpNorm_sub_le (regular_moment (u n) (2*p))
      (g := ⇑f.val) (by exact_mod_cast (show 1 ≤ 2*p by omega))
    rw [← toReal_eLpNorm,← eLpNorm_congr_ae (Lp.coeFn_sub _ _),toReal_eLpNorm] at hs
    exact hs.trans (add_le_add hu le_rfl)
  have ht := tendsto_iff_dist_tendsto_zero.mp f.property.1.1
  have hv : Tendsto (fun n => moment 2 (u n - f)) atTop (𝓝 0) := by
    simp only [moment,Nat.cast_ofNat,Submodule.coe_sub,← toReal_eLpNorm]
    simp only [dist_eq_norm,Lp.norm_def] at ht
    exact ht
  have hu := hv.mul_const (D^(p-1))
  rw [zero_mul] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds (show 0 < ε^p by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lpNorm_nonneg]
  apply lt_of_pow_lt_pow_left₀ p hε.le
  exact (Moment.interpolate hp (regular_moment (u n-f) (2*p))).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (moment_nonneg _ _) (hm n) _) (moment_nonneg _ _)) hn)

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem exterior_finset_le (B : Finset Site) : Reference.exterior A B ≤
    inferInstanceAs (MeasurableSpace (Site → A)) :=
  (Set.measurable_restrict (↑B : Set Site)ᶜ).comap_le

omit [Nonempty A] in
theorem table_exterior {B T : Finset Site} (h : Disjoint T B) (f : (↥T → A) → ℝ) :
    AEStronglyMeasurable[Reference.exterior A B] (⇑((Hilbert.tests q).expand T f)) q.toMeasure := by
  let o := (↑B : Set Site)ᶜ
  have ho : Measurable[Reference.exterior A B] (o.domRestrict (π := fun _ => A)) := comap_measurable _
  have hr : Measurable[Reference.exterior A B] (T.restrict (π := fun _ => A)) := by
    let _ : MeasurableSpace (Site → A) := Reference.exterior A B
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply (⟨i.val,fun hi => Finset.disjoint_left.mp h i.property hi⟩ : o)).comp ho
  exact ((measurable_of_finite f).comp hr).aestronglyMeasurable.congr
    (Terminal.evaluate_word q T f).symm

theorem fill_exterior (e : Estimates hk) (a : Site → A) (l : List Site) (f : regular hk) :
    AEStronglyMeasurable[Reference.exterior A l.toFinset] (⇑(fill e a l f).val) q.toMeasure := by
  classical
  let B := l.toFinset
  let P := lpMeas ℝ ℝ (Reference.exterior A B) 2 q.toMeasure
  let _ : Fact (Reference.exterior A B ≤ inferInstanceAs (MeasurableSpace (Site → A))) :=
    ⟨exterior_finset_le B⟩
  have hc : IsClosed (P : Set (Hilbert q)) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace P)).isClosed
  let x := fun n => restrictTest e (cubes.box n) f
  let y := fun n => (fill e a l (x n)).val
  have hS := fill_strong e a l (restrict_strong e f)
  have ht : Tendsto y atTop (𝓝 (fill e a l f).val) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [y,x,Submodule.coe_sub,← toReal_eLpNorm,Lp.norm_def,Nat.cast_ofNat] using hS 2 le_rfl
  apply (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp
  refine hc.mem_of_tendsto ht (.of_forall fun n => ?_)
  let T := cubes.box n
  let g := fun w => (source hk).average T w f.val
  have hx : x n = tableTest e T g := by
    apply Subtype.ext
    change (source hk).localize T f.val = _
    rw [Sample.localize_apply,Sample.projection,tableTest_val]
  obtain ⟨j,hj⟩ := fill_table e a l T g
  rw [show y n = _ from congrArg (fun z : regular hk => (fill e a l z).val) hx,hj]
  exact (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mpr (table_exterior sdiff_disjoint j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
