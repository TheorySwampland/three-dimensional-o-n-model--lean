module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Definition.Continuum

/-!
# The charge identity at separated spins

For product tests with one component in each slot the smeared identity
is an integral of a continuous function of the spin positions. Products
of tests determine this function, so the identity holds pointwise.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Scaling NonGaussian Filter MeasureTheory
open Current.Insertion (flow slope slope_continuous slope_compact turn exchange tests
  moment_tests)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {G : Mixed} {L : Insertion}
  {n : ℕ} {l : Fin n → Fin 2} {y : Config 2 n} {ξ : RealTest} {φ : Fin n → RealTest}

/-- Tests whose supports contain only clear configurations. -/
def Supported (ξ : RealTest) (φ : Fin n → RealTest) : Prop :=
  (∀ k, HasCompactSupport ⇑(φ k)) ∧
    ∀ x : Config 2 n, (∀ k, x k ∈ tsupport ⇑(φ k)) → Clear ξ x

private theorem joint_integrable (hξ : HasCompactSupport ⇑ξ)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hφ : Supported ξ φ) (i : Fin 3) (l : Fin n → Fin 2) :
    Integrable (fun q : Config 2 n × Point 2 =>
      slope ξ i q.2 * flow G (axis i) l q.2 q.1 * ∏ k, φ k (q.1 k)) (volume.prod volume) := by
  let P : Config 2 n → ℝ := fun x => ∏ k, φ k (x k)
  let H : Config 2 n × Point 2 → ℝ := fun q => slope ξ i q.2 * flow G (axis i) l q.2 q.1 * P q.1
  let A : Set (Config 2 n × Point 2) :=
    (Set.univ.pi fun k => tsupport ⇑(φ k)) ×ˢ tsupport (slope ξ i)
  have hA : IsCompact A :=
    (isCompact_univ_pi fun k => (hφ.1 k).isCompact).prod (slope_compact hξ i).isCompact
  have hs : Function.support H ⊆ A := by
    intro q hq
    have h := mul_ne_zero_iff.mp hq
    have h' := mul_ne_zero_iff.mp h.1
    refine ⟨fun k _ => subset_tsupport _ ?_, subset_tsupport _ h'.1⟩
    exact Finset.prod_ne_zero_iff.mp h.2 k (Finset.mem_univ k)
  have hP : Continuous P := continuous_finsetProd _ fun k _ =>
    (φ k).continuous.comp (continuous_apply k)
  have hc : Continuous H := by
    refine continuous_of_tsupport fun q hq => ?_
    have hq' := closure_minimal hs hA.isClosed hq
    exact (integrand_continuousAt hg i (hφ.2 q.1 fun k => hq'.1 k trivial) q.2).mul
      (hP.comp continuous_fst).continuousAt
  have hi : Integrable H volume := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hA hs)
  rwa [Measure.volume_eq_prod] at hi

/-- The left side for component tests, after exchanging the integrals. -/
theorem gradient_tests (hr : RepresentsCurrent G L) (hξ : HasCompactSupport ⇑ξ)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hφ : Supported ξ φ) (l : Fin n → Fin 2) :
    (Integrable fun x => gradientFlow G ξ l x * ∏ k, φ k (x k)) ∧
      gradientPairing L ξ (words φ l) = ∫ x, gradientFlow G ξ l x * ∏ k, φ k (x k) := by
  have hi (i : Fin 3) := joint_integrable hξ hg hφ i l
  have hs (i : Fin 3) : Integrable fun x : Config 2 n =>
      (∫ p, slope ξ i p * flow G (axis i) l p x) * ∏ k, φ k (x k) := by
    simpa only [integral_mul_const] using (hi i).integral_prod_left
  have he (x : Config 2 n) : gradientFlow G ξ l x * ∏ k, φ k (x k) =
      ∑ i, (∫ p, slope ξ i p * flow G (axis i) l p x) * ∏ k, φ k (x k) := by
    rw [gradientFlow, Finset.sum_mul]
  simp only [he]
  refine ⟨integrable_finsetSum _ fun i _ => hs i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hs i, gradientPairing]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL (p : Point 2) : L n i (words φ l) p =
      ∫ x, flow G (axis i) l p x * ∏ k, φ k (x k) := by
    rw [(hr n i (words φ l) p (words_compact φ l hφ.1)).2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    simp only [words_product, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  calc
    _ = ∫ p, ∫ x, slope ξ i p * flow G (axis i) l p x * ∏ k, φ k (x k) := by
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only
      rw [hL, ← integral_const_mul]
      simp only [mul_assoc]
      rfl
    _ = ∫ x, ∫ p, slope ξ i p * flow G (axis i) l p x * ∏ k, φ k (x k) :=
      (integral_integral_swap (hi i)).symm
    _ = _ := by simp only [integral_mul_const]

/-- The right side for component tests in terms of the magnetic kernel. -/
theorem rotated_tests (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hφ : ∀ k, HasCompactSupport ⇑(φ k)) (ξ : RealTest) (l : Fin n → Fin 2) :
    (Integrable fun x => rotated K ξ l x * ∏ k, φ k (x k)) ∧
      (∑ k, mixedMoment μ (Function.update (words φ l) k (variation ξ (words φ l k)))) =
        ∫ x, rotated K ξ l x * ∏ k, φ k (x k) := by
  have hc (k : Fin n) : ∀ j, HasCompactSupport
      ⇑(Function.update (words φ l) k (variation ξ (words φ l k)) j) :=
    Lattice.Contact.varied_compact (words_compact φ l hφ) ξ k
  have hm (k : Fin n) := moment_tests h (hc k)
  have hi (k : Fin n) : Integrable fun x : Config 2 n =>
      turn (l k) * K n (exchange k l) x * ξ (x k) * ∏ j, φ j (x j) := by
    refine ((hm k).1 (exchange k l)).congr (.of_forall fun x => ?_)
    dsimp only
    rw [tests_rotated, ite_eq_left rfl]
    ring
  have he (x : Config 2 n) : rotated K ξ l x * ∏ k, φ k (x k) =
      ∑ k, turn (l k) * K n (exchange k l) x * ξ (x k) * ∏ j, φ j (x j) := by
    rw [rotated, Finset.sum_mul]
  simp only [he]
  refine ⟨integrable_finsetSum _ fun k _ => hi k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hi k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hm k).2, Finset.sum_eq_single (exchange k l)]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [tests_rotated, ite_eq_left rfl]
    ring
  · intro l' _ hl
    simp only [tests_rotated, ite_eq_right hl, mul_zero, integral_zero]
  · simp

/-- One angle and one separated magnetic word. -/
theorem gradient_eq_rotated (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hr : RepresentsCurrent G L) (hw : UnitWard μ L)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hξ : HasCompactSupport ⇑ξ) (hy : Clear ξ y) (l : Fin n → Fin 2) :
    gradientFlow G ξ l y = rotated K ξ l y := by
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp (clear_open ξ) y hy
  have hc : ContinuousOn (fun x => gradientFlow G ξ l x - rotated K ξ l x) (Metric.ball y δ) :=
    ((gradientFlow_continuousOn hξ hg l).sub (rotated_continuousOn
      (fun m l => (h.separated m l).1.continuousOn) ξ l)).mono hs
  refine sub_eq_zero.mp (zero_of_tests hδ hc fun φ hφ hsub => ?_)
  have hφ' : Supported ξ φ := by
    refine ⟨hφ, fun x hx => hs ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    exact fun k => hsub k (hx k)
  obtain ⟨h₁, e₁⟩ := gradient_tests hr hξ hg hφ' l
  obtain ⟨h₂, e₂⟩ := rotated_tests h hφ ξ l
  simp only [sub_mul]
  rw [integral_sub h₁ h₂, ← e₁, ← e₂, sub_eq_zero]
  exact hw n (words φ l) (words_compact φ l hφ) ξ hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
