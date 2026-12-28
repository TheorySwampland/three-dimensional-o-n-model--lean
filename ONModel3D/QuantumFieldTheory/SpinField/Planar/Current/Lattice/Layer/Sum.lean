module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cell
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-!
# The averaged covariance of two planar fields

Sum the bound for pairs of sites over both fields. The field strengths
are then integrated over the unit square and exchanged with the
average over the observed spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Set
open StatisticalMechanics.LeeYang (prior)
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (vacuum vacuum_pos)
open NonGaussian.Bridge.Prediction
open scoped Topology ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) (S : Finset I) (h k : I → Fin 2 → ℝ)

/-- The paths between two fields that avoid the observed set. -/
def crossing : ℝ := ∑ a, ∑ b, size h a * size k b * (misses g S a b).toReal

theorem crossing_nonneg : 0 ≤ crossing g S h k :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (size_nonneg h a) (size_nonneg k b)) ENNReal.toReal_nonneg

theorem reading_sum {ι : Type} [Fintype ι] (w : ι → ℝ) {F : ι → (I → Spin 2) → ℝ}
    (hF : ∀ i, Continuous (F i)) (ξ : I → Spin 2) (u v : ℝ) :
    reading g S h k (fun σ => ∑ i, w i * F i σ) ξ u v =
      ∑ i, w i * reading g S h k (F i) ξ u v := by
  have hc (i : ι) : Continuous fun σ : I → Spin 2 =>
      F i σ * Real.exp (u * plane h σ + v * plane k σ) * density g 1 σ :=
    ((hF i).mul (Real.continuous_exp.comp ((continuous_const.mul (plane_cont h)).add
      (continuous_const.mul (plane_cont k))))).mul (density_one g)
  have hi (i : ι) := (((hc i).comp (splice_left S ξ)).integrable_of_hasCompactSupport
    (μ := prior I 2) (.of_compactSpace _)).const_mul (w i)
  simp only [reading, fixedMoment, ← integral_const_mul]
  refine Eq.trans ?_ (integral_finsetSum Finset.univ fun i _ => hi i)
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
theorem plane_pairs (σ : I → Spin 2) :
    plane h σ = ∑ p : I × Fin 2, h p.1 p.2 * coord p.2 p.1 σ := by
  rw [plane, Fintype.sum_prod_type]

theorem joint_sum (ξ : I → Spin 2) (u v : ℝ) :
    joint g S h k ξ u v = ∑ p : I × Fin 2, ∑ q : I × Fin 2,
      h p.1 p.2 * k q.1 q.2 * cell g S h k p q ξ u v := by
  have e₁ (f : I → Fin 2 → ℝ) : reading g S h k (plane f) ξ u v =
      ∑ p : I × Fin 2, f p.1 p.2 * reading g S h k (coord p.2 p.1) ξ u v := by
    rw [← reading_sum g S h k _ fun p => coord_cont _ _]
    exact congrArg (fun F => reading g S h k F ξ u v) (funext (plane_pairs f))
  have e₂ : reading g S h k (fun σ => plane h σ * plane k σ) ξ u v =
      ∑ p : I × Fin 2, ∑ q : I × Fin 2, h p.1 p.2 * k q.1 q.2 *
        reading g S h k (fun σ => coord p.2 p.1 σ * coord q.2 q.1 σ) ξ u v := by
    rw [← Fintype.sum_prod_type', ← reading_sum g S h k
      (fun r : (I × Fin 2) × I × Fin 2 => h r.1.1 r.1.2 * k r.2.1 r.2.2)
      (F := fun r σ => coord r.1.2 r.1.1 σ * coord r.2.2 r.2.1 σ)
      fun r => (coord_cont _ _).mul (coord_cont _ _)]
    refine congrArg (fun F => reading g S h k F ξ u v) (funext fun σ => ?_)
    rw [plane_pairs, plane_pairs, Finset.sum_mul_sum]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [joint, e₁ h, e₁ k, e₂, Finset.sum_div, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cell]
  ring

variable {h k}

/-- The average for fixed field strengths. -/
theorem joint_average (hh : ∀ i ∈ S, h i = 0) (hk : ∀ i ∈ S, k i = 0) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ ξ, |joint g S h k ξ u v| ∂prior I 2) ≤
      top g h k / 2 * vacuum g 1 * crossing g S h k := by
  have hV := vacuum_pos g 1
  have hi (p q : I × Fin 2) : Integrable (fun ξ => |cell g S h k p q ξ u v|) (prior I 2) :=
    (((cell_cont g S h k p q).comp (by fun_prop :
      Continuous fun ξ : I → Spin 2 => (ξ, u, v))).abs).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hj (p q : I × Fin 2) := (hi p q).const_mul (|h p.1 p.2| * |k q.1 q.2|)
  have hs := fun p : I × Fin 2 => integrable_finsetSum Finset.univ fun q _ => hj p q
  have hm : (∫ ξ, |joint g S h k ξ u v| ∂prior I 2) ≤
      ∫ ξ, ∑ p : I × Fin 2, ∑ q : I × Fin 2,
        |h p.1 p.2| * |k q.1 q.2| * |cell g S h k p q ξ u v| ∂prior I 2 := by
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (integrable_finsetSum Finset.univ fun p _ => hs p) (.of_forall fun ξ => ?_)
    dsimp only
    rw [joint_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_))
    rw [abs_mul, abs_mul]
  refine hm.trans ?_
  rw [integral_finsetSum _ fun p _ => hs p]
  simp only [integral_finsetSum _ fun q _ => hj _ q, integral_const_mul]
  have hb (p q : I × Fin 2) : |h p.1 p.2| * |k q.1 q.2| *
      (∫ ξ, |cell g S h k p q ξ u v| ∂prior I 2) ≤
        |h p.1 p.2| * |k q.1 q.2| *
          (top g h k / 2 * vacuum g 1 * (misses g S p.1 q.1).toReal) := by
    by_cases hp : p.1 ∈ S
    · simp [hh _ hp]
    by_cases hq : q.1 ∈ S
    · simp [hk _ hq]
    refine mul_le_mul_of_nonneg_left ((cell_average g S h k hp hq u v).trans ?_) (by positivity)
    have := growth_le g h k hu hv
    gcongr
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hb p q).trans (le_of_eq ?_)
  simp only [crossing, size, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

theorem inner_cont : Continuous fun z : (I → Spin 2) × ℝ =>
    ∫ v in (0 : ℝ)..1, |joint g S h k z.1 z.2 v| := by
  have hm : Continuous fun y : ((I → Spin 2) × ℝ) × ℝ => (y.1.1, y.1.2, y.2) := by fun_prop
  have hc := (joint_cont g S h k).abs.comp hm
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : (I → Spin 2) × ℝ) v => |joint g S h k z.1 z.2 v|) (μ := volume) hc 0 1
  exact h

omit [DecidableEq I] in
private theorem swap {F : (I → Spin 2) × ℝ → ℝ} (hF : Continuous F) :
    (∫ ξ, (∫ u in (0 : ℝ)..1, F (ξ, u)) ∂prior I 2) =
      ∫ u in (0 : ℝ)..1, ∫ ξ, F (ξ, u) ∂prior I 2 := by
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  refine integral_integral_swap (f := fun ξ u => F (ξ, u)) ?_
  have h := (hF.continuousOn.integrableOn_compact (μ := (prior I 2).prod volume)
    (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h

/-- The average after integrating both field strengths. -/
theorem joint_double (hh : ∀ i ∈ S, h i = 0) (hk : ∀ i ∈ S, k i = 0) :
    (∫ ξ, (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |joint g S h k ξ u v|) ∂prior I 2) ≤
      top g h k / 2 * vacuum g 1 * crossing g S h k := by
  let M := top g h k / 2 * vacuum g 1 * crossing g S h k
  have hb {F : ℝ → ℝ} (hF : ∀ u ∈ Icc (0 : ℝ) 1, |F u| ≤ M) : |∫ u in (0 : ℝ)..1, F u| ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := F)
      (C := M) fun u hu => hF u ?_
    · simpa using h
    · rw [uIoc_of_le zero_le_one] at hu
      exact Ioc_subset_Icc_self hu
  have hs := swap (inner_cont g S (h := h) (k := k))
  dsimp only at hs
  rw [hs]
  refine (le_abs_self _).trans (hb fun u hu => ?_)
  have hm : Continuous fun z : (I → Spin 2) × ℝ => (z.1, u, z.2) := by fun_prop
  have hc := (joint_cont g S h k).abs.comp hm
  have ht := swap hc
  dsimp only [Function.comp_apply] at ht
  rw [ht]
  refine hb fun v hv => ?_
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact joint_average g S hh hk hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
