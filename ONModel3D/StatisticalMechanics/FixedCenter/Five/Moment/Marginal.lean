module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Signal
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
import Mathlib.MeasureTheory.Integral.Prod

/-! After truncation the marginal in the share at one site is a polynomial
of degree at most twice the cutoff. Both sections are evaluated in that
share, one directly and one after reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Polynomial Finset Split Set
open scoped unitInterval

theorem reflected_degree : (1 - X : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

private theorem integrated_reflection {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : Ω → ℕ → ℝ} (ha : ∀ n, Continuous fun q => a q n)
    (hb : ∀ n, Continuous fun q => b q n) (K : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ K+K ∧ ∀ z : ℝ,
      P.eval z = ∫ q, Slope.low (a q) K z * Slope.low (b q) K (1-z) ∂μ := by
  let c (n m : ℕ) (q : Ω) := a q n * b q m
  let L := Finset.range (K+1)
  refine ⟨∑ n ∈ L, ∑ m ∈ L, C (∫ q, c n m q ∂μ) * (X ^ n * (1-X) ^ m), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun n hn =>
      natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le ?_ ?_)
    · exact (natDegree_X_pow n).trans_le (mem_range_succ_iff.mp hn)
    · exact (natDegree_pow_le_of_le m reflected_degree).trans
        ((Nat.mul_one m).trans_le (mem_range_succ_iff.mp hm))
  intro z
  have hq (q : Ω) : Slope.low (a q) K z * Slope.low (b q) K (1-z) =
      ∑ n ∈ L, ∑ m ∈ L, c n m q * (z ^ n * (1-z) ^ m) := by
    rw [Slope.low_eq, Slope.low_eq, Finset.sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun m _ => mul_mul_mul_comm _ _ _ _
  have hi (n m) : Integrable (fun q => c n m q * (z ^ n * (1-z) ^ m)) μ :=
    (((ha n).mul (hb m)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, hq]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => hi n m)]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun m _ => hi n m)]
  exact sum_congr rfl fun m _ => (integral_mul_const _ _).symm

variable {V E : Type} [Fintype V] [DecidableEq V]

private theorem marginal_integral (i : V) {f : (V → I) → ℝ} (hf : Continuous f)
    {P : ℝ[X]} (he : ∀ z : I, P.eval z.val = ∫ q : V → I, f (Function.update q i z))
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ q, f q * g (q i).val) = ∫ t in Icc (0:ℝ) 1, P.eval t * g t := by
  have hc : Continuous (fun q : V → I => f q * g (q i).val) := hf.mul (by fun_prop)
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hm : MeasurePreserving (fun p : (V → I) × I => Function.update p.1 i p.2)
      (volume.prod volume) volume := by
    rw [volume_pi]
    exact Stiffness.Mark.measurePreserving_update _ i
  have hr := integral_map hm.measurable.aemeasurable
    (f := fun q => f q * g (q i).val) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  have hj : Integrable (fun p : (V → I) × I => f (Function.update p.1 i p.2) *
      g (Function.update p.1 i p.2 i).val) (volume.prod volume) := hm.integrable_comp_of_integrable hi
  rw [hm.map_eq, integral_prod_symm _ hj] at hr
  have hp : Continuous (fun t => P.eval t * g t) := P.continuous.mul hg
  have ht := unitInterval.measurePreserving_subtypeVal
  have ha := integral_map ht.measurable.aemeasurable (hp.aestronglyMeasurable (μ := volume.map _))
  rw [ht.map_eq] at ha
  rw [hr, ha]
  simp only [Function.update_self, integral_mul_const, he]

omit [Fintype V] in
theorem update_share (d : V → ℝ) (q : V → I) (i : V) (z : I) :
    x d (Function.update q i z) = Function.update (x d q) i (z.val*d i) ∧
    d - x d (Function.update q i z) = Function.update (d-x d q) i ((1-z.val)*d i) := by
  constructor <;> funext j <;> by_cases hj : j = i
  · subst j
    simp [x, mul_comm]
  · simp [x, Function.update_of_ne hj]
  · subst j
    simp [x, mul_comm]
    ring
  · simp [x, Function.update_of_ne hj]

variable [Fintype E] {u v : E → V} {J : E → ℝ} {D : ℝ}

theorem marginal (h : Network u v J D) (s : E → ℝ) (d : V → ℝ) (i : V) (K : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ K+K ∧ ∀ g : ℝ → ℝ, Continuous g →
      (∫ q, sectionMass u v J s d i K q * g (q i).val) =
        ∫ t in Icc (0:ℝ) 1, P.eval t * g t := by
  let a (q : V → I) (n : ℕ) := Angular.coeff u v J s (x d q) i n * d i ^ n
  let b (q : V → I) (n : ℕ) := Angular.coeff u v J 0 (d-x d q) i n * d i ^ n
  have ha (n) : Continuous fun q => a q n :=
    ((Angular.continuous_coeff h s i n).comp (x_cont d)).mul continuous_const
  have hb (n) : Continuous fun q => b q n :=
    ((Angular.continuous_coeff h 0 i n).comp (continuous_const.sub (x_cont d))).mul continuous_const
  obtain ⟨P,hP,he⟩ := integrated_reflection (μ := volume) ha hb K
  refine ⟨P,hP, fun g hg => marginal_integral i (continuous_sectionMass h s d i K)
    (P := P) (fun z => ?_) hg⟩
  rw [he]
  refine integral_congr_ae (.of_forall fun q => ?_)
  obtain ⟨hx,hy⟩ := update_share d q i z
  dsimp only
  rw [sectionMass, hy, hx, trunc_update, trunc_update]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
