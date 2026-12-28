module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Colour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-! For a test in the physical annulus, each even power can be bounded
by two single-colour readings. The comparison is applied separately to
these powers, before taking a joint magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus

open Filter MeasureTheory Critical
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Window (normalized)
open Taylor (moment loss)
open scoped Topology ENNReal

variable {ι : Type*} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
  {t C : ℝ} {k : ℕ}

def twice (g : Annulus t) (a : Fin 2) : Annulus t :=
  let h := component (a,project g a)
  ⟨(2 : ℝ) • h.val, fun x hx => h.property x fun he => hx (by
    change (2 : ℝ) • h.val x = 0
    rw [he,smul_zero])⟩

theorem compact (g : Annulus t) : HasCompactSupport ⇑g.val := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*t))
    fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (g.property x hx).2

theorem power_le (g : Annulus t) (ω : Field 2) (hk : Even k) :
    ω g.val ^ k ≤ ω (twice g 0).val ^ k + ω (twice g 1).val ^ k := by
  have ha := congrArg ω (sum_component_project g.val)
  let V := fun i : Fin 2 => componentTest (N := 2) i (projectTest (N := 2) i g.val)
  change ω (∑ i : Fin 2, V i) = ω g.val at ha
  rw [Fin.sum_univ_two,map_add] at ha
  have he : ω (twice g 0).val + ω (twice g 1).val = 2 * ω g.val := by
    change ω ((2 : ℝ) • componentTest (N := 2) 0 (projectTest (N := 2) 0 g.val)) +
      ω ((2 : ℝ) • componentTest (N := 2) 1 (projectTest (N := 2) 1 g.val)) = _
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_add]
    exact congrArg (2 * ·) ha
  have h₁ := abs_add_le (ω (twice g 0).val) (ω (twice g 1).val)
  rw [he,abs_mul,abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h₁
  rw [← hk.pow_abs,← hk.pow_abs (ω (twice g 0).val),← hk.pow_abs (ω (twice g 1).val)]
  rcases le_total |ω (twice g 0).val| |ω (twice g 1).val| with h | h
  · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (abs_nonneg _)
      (by linarith only [h₁,h]) _)
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (abs_nonneg _)
      (by linarith only [h₁,h]) _) (by positivity)

theorem continuous_normalized (h : Realizes ν S p u Q) (hS : IsRawField S)
    (i : ℕ) : Continuous (normalized h i) :=
  (lattice_scaled hS (probeUnit ν S p)).continuous _

def value (h : Realizes ν S p u Q) (i : ℕ) (g : SpinTest 2) (σ : SpinConfiguration 2) :=
  normalized h i σ g

theorem continuous_value (h : Realizes ν S p u Q) (hS : IsRawField S)
    (i : ℕ) (g : SpinTest 2) : Continuous (value h i g) :=
  (continuous_eval_const _).comp (continuous_normalized h hS i)

theorem single_twice (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (i : ℕ) (g : Annulus t) (a : Fin 2) :
    Single (sites t (u i)) a (value h i (twice g a).val) := by
  let D := (all t).table h hν hS hp ht id
  have hv (σ : SpinConfiguration 2) :
      value h i (twice g a).val σ = 2 * D.read t (u i) i σ (a,project g a) := by
    have he := (all t).table_read h hν hS hp ht id i σ
    change D.read t (u i) i σ = _ at he
    rw [he]
    change normalized h i σ ((2 : ℝ) • (component (a,project g a)).val) = _
    rw [map_smul,smul_eq_mul]
    rfl
  refine ⟨(continuous_value h hS _ _).measurable,fun σ τ he => ?_⟩
  rw [hv,hv]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
  exact congrArg (fun b => D.window i (a,project g a) x * b / unit t (u i))
    (he x x.property)

private theorem single_moment {F : SpinConfiguration 2 → ℝ} {P : Pair}
    (hC : 0 ≤ C) (hk : Even k) (hf : Continuous F)
    (hd : (fieldMeasure P).toMeasure.map F ≤ ENNReal.ofReal C • vacuum.map F) :
    moment (fieldMeasure P).toMeasure F k ≤ C * moment vacuum F k := by
  have hi : Integrable (fun x : ℝ => x ^ k) (vacuum.map F) :=
    (integrable_map_measure (by fun_prop) hf.measurable.aemeasurable).mpr
      ((hf.pow k).integrable_of_hasCompactSupport (.of_compactSpace _))
  have h := integral_mono_measure hd (.of_forall fun x => hk.pow_nonneg x)
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
    integral_map hf.measurable.aemeasurable (by fun_prop),
    integral_map hf.measurable.aemeasurable (by fun_prop)] at h
  exact h

theorem measured_power (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (i : ℕ) (g : Annulus t)
    (P : Pair) (hC : 0 ≤ C) (hk : Even k)
    (hd : ∀ {a : Fin 2} {F : SpinConfiguration 2 → ℝ}, Single (sites t (u i)) a F →
      (fieldMeasure P).toMeasure.map F ≤ ENNReal.ofReal C • vacuum.map F) :
    moment (fieldMeasure P).toMeasure (value h i g.val) k ≤
      C * moment vacuum (value h i (twice g 0).val) k +
      C * moment vacuum (value h i (twice g 1).val) k := by
  have hm (a : Fin 2) := single_moment hC hk (continuous_value h hS i _)
    (hd (single_twice h hν hS hp ht i g a))
  have hi (f : SpinTest 2) :
      Integrable (fun σ => value h i f σ ^ k) (fieldMeasure P).toMeasure :=
    ((continuous_value h hS i f).pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine le_trans ?_ (add_le_add (hm 0) (hm 1))
  rw [moment,moment,moment,← integral_add (hi _) (hi _)]
  exact integral_mono (hi _) ((hi _).add (hi _)) fun σ => power_le g (normalized h i σ) hk

theorem vacuum_power (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (g : SpinTest 2) (k : ℕ) :
    Tendsto (fun i => moment vacuum (value h i g) k) atTop
      (𝓝 (moment Q.toMeasure (fun ω => ω g) k)) := by
  have he := (h.limit.2 k (fun _ => g)).2.2
  simp only [mixedMoment,Fin.prod_const] at he
  refine he.congr fun i => ?_
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    (f := fun ω : Field 2 => ω g ^ k)
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable
      ((continuous_eval_const g).pow k).aestronglyMeasurable]
  exact congrArg (fun M : ProbabilityMeasure (SpinConfiguration 2) =>
    moment M.toMeasure (value h i g) k)
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)

theorem vacuum_loss (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (g : Annulus t) :
    Tendsto (loss (moment Q.toMeasure (fun ω => ω g.val))) atTop (𝓝 0) :=
  Taylor.loss_limit (continuous_eval_const g.val).measurable
    (FirstZero.Identify.integrable_eval (FirstZero.cluster_regular hν hS hp h.cluster)
      g.val (compact g) 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
