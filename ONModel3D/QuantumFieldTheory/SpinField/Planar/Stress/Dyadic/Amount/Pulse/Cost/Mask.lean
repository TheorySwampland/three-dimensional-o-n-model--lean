module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Panel

/-! The cost of a masked subtable as an integrated sum of pinned covariance moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

variable {I K E : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

variable (x : K → I) (b : K → ℝ) (m : K → Bool)

/-- Scale exactly the pairs of coordinates marked for addition. -/
def stage (t : ℝ) (k : K) : ℝ := if m k then Real.sqrt t * b k else b k

def panel (t : ℝ) := Channel.paired x (stage b m t)

def select (u : K × Fin 2) := m u.1

omit [Fintype I] in
theorem scalar_reveal (ξ : I → Spin 2) (t : ℝ) :
    reveal ((Channel.paired x b).scalar S ξ) (select m) t = (panel x b m t).scalar S ξ := by
  funext u η
  cases h : m u.1 <;>
    simp [reveal, amplitude, select, panel, stage, Channel.scalar, Channel.input,
      Channel.signal, Channel.paired, h, mul_assoc]

def term (i : Fin 2) (a : I) (u : K × Fin 2) (ξ : I → Spin 2) (t : ℝ) : ℝ :=
  if m u.1 then b u.1 ^ 2 * cross (hidden g S ξ)
    ((panel x b m t).scalar S ξ) (spin S ξ i a) (spin S ξ u.2 (x u.1)) else 0

theorem measurable_term (i : Fin 2) (a : I) (u : K × Fin 2) :
    Measurable (Function.uncurry (term g S x b m i a u)) := by
  change Measurable (fun p : (I → Spin 2) × ℝ => term g S x b m i a u p.1 p.2)
  by_cases hu : m u.1 = true
  · simp only [term, ite_eq_left hu]
    refine measurable_const.mul (measurable_cross_family (E := (I → Spin 2) × ℝ)
      (fun p => hidden g S p.1) ((hidden_measurable g S).comp measurable_fst)
      (S := fun p => (panel x b m p.2).scalar S p.1)
      (X := fun p => spin S p.1 i a) (Y := fun p => spin S p.1 u.2 (x u.1)) ?_
      ((spin_measurable S i a).comp (measurable_fst.fst.prodMk measurable_snd))
      ((spin_measurable S u.2 (x u.1)).comp (measurable_fst.fst.prodMk measurable_snd)))
    intro v
    have hv : Measurable fun p : ((I → Spin 2) × ℝ) × (I → Spin 2) => stage b m p.1.2 v.1 := by
      by_cases h : m v.1 = true
      · simp only [stage, ite_eq_left h]
        exact measurable_fst.snd.sqrt.mul_const _
      simp only [stage, ite_eq_right h]
      exact measurable_const
    exact hv.mul ((spin_measurable S v.2 (x v.1)).comp (measurable_fst.fst.prodMk measurable_snd))
  simp only [term, ite_eq_right hu]
  exact measurable_const

theorem term_bound (i : Fin 2) (a : I) (u : K × Fin 2) (ξ : I → Spin 2) (t : ℝ) :
    |term g S x b m i a u ξ t| ≤ b u.1 ^ 2 * 2 ^ 2 := by
  unfold term
  split
  · rw [abs_mul, abs_pow, sq_abs, cross_eq]
    refine mul_le_mul_of_nonneg_left (abs_mean _ fun y => ?_) (sq_nonneg _)
    rw [abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Channel.cov_bound ..) 2
  rw [abs_zero]
  positivity

/-- The mean square change in the prediction with all noises coupled. -/
def change {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (T : K × Fin 2 → Ω → ℝ) (X : Ω → ℝ) (mask : K → Bool) :=
  ∫ p, (mean μ T X p - mean μ (reveal T (select mask) 0) X p) ^ 2
    ∂μ.toMeasure.prod (Heat.noise (K × Fin 2))

theorem change_eq (i : Fin 2) (a : I) (ξ : I → Spin 2) :
    change (hidden g S ξ) ((Channel.paired x b).scalar S ξ) (spin S ξ i a) m =
      ∫ t in (0 : ℝ)..1, ∑ u, term g S x b m i a u ξ t := by
  rw [change, integral_mask _ ((Channel.paired x b).scalar_cont S ξ) (spin_cont S ξ i a)]
  simp_rw [scalar_reveal S x b m ξ]
  congr 1
  funext t
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := cross_const_mul (hidden g S ξ) ((panel x b m t).scalar S ξ) (spin S ξ i a)
    (spin S ξ u.2 (x u.1)) 1 (b u.1)
  simp only [one_mul, one_pow] at h
  unfold term select
  split
  · exact h
  rfl

def fee (i : Fin 2) (a : I) (t : ℝ) : ℝ :=
  ∑ k, if m k then b k ^ 2 * ∑ j, (panel x b m t).moment g S i j a (x k) 2 else 0

theorem sum_eq_fee (i : Fin 2) (a : I) (t : ℝ) :
    (∫ ξ, ∑ u, term g S x b m i a u ξ t ∂(pins g S).toMeasure) = fee g S x b m i a t := by
  have hi (u) : Integrable (fun ξ => term g S x b m i a u ξ t) (pins g S).toMeasure := by
    refine Integrable.of_bound ((measurable_term g S x b m i a u).comp
      measurable_prodMk_right).aestronglyMeasurable (b u.1 ^ 2 * 2 ^ 2) (.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]
    exact term_bound g S x b m i a u ξ t
  rw [integral_finsetSum _ fun u _ => hi u, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases h : m k <;> simp [term, h, integral_const_mul, integral_cross, mul_add]

theorem average_change (i : Fin 2) (a : I) :
    (∫ ξ, change (hidden g S ξ) ((Channel.paired x b).scalar S ξ)
      (spin S ξ i a) m ∂(pins g S).toMeasure) =
      ∫ t in (0 : ℝ)..1, fee g S x b m i a t := by
  let π := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hp : IsProbabilityMeasure π := ⟨by simp [π, Real.volume_Ioc]⟩
  let F (p : (I → Spin 2) × ℝ) := ∑ u, term g S x b m i a u p.1 p.2
  have hi : Integrable F ((pins g S).toMeasure.prod π) := by
    refine integrable_finsetSum _ fun u _ => ?_
    refine Integrable.of_bound (measurable_term g S x b m i a u).aestronglyMeasurable
      (b u.1 ^ 2 * 2 ^ 2) (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact term_bound g S x b m i a u p.1 p.2
  simp_rw [change_eq g S x b m i a, intervalIntegral.integral_of_le zero_le_one]
  change (∫ ξ, ∫ t, F (ξ,t) ∂π ∂(pins g S).toMeasure) = ∫ t, fee g S x b m i a t ∂π
  rw [← integral_prod F hi, integral_prod_symm F hi]
  exact integral_congr_ae (.of_forall (sum_eq_fee g S x b m i a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
