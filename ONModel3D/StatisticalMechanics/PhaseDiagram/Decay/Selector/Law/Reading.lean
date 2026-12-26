module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Tag

/-! The finite law of two rooted marks on a circle. Only boundedness on the support
is required at a fixed lattice and mesh, no estimates uniform in the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

/-- The two sets of tube times and their common measure. -/
structure Reading (k : ℕ) where
  Space : Type
  [measurable : MeasurableSpace Space]
  law : Measure Space
  [finite : IsFiniteMeasure law]
  left : Space → Fin k → ℝ
  right : Space → Fin k → ℝ
  meas : ∀ i, Measurable (fun ω => left ω i) ∧ Measurable (fun ω => right ω i)
  half : ∀ᵐ ω ∂law, ∀ i, 0 ≤ left ω i ∧ 0 ≤ right ω i
  integrable : ∀ d d', Integrable (fun ω => powers d (left ω) * powers d' (right ω)) law

attribute [instance] Reading.measurable Reading.finite

variable {k : ℕ} (R : Reading k)

/-- One joint moment. -/
def Reading.moment (d d' : Fin k →₀ ℕ) : ℝ :=
  ∫ ω, powers d (R.left ω) * powers d' (R.right ω) ∂R.law

/-- The mean weight at the first root. -/
def Reading.hit (κ : ℝ) := ∫ ω, weight κ (R.left ω) ∂R.law

theorem Reading.left_moment (i : Fin k) (p : ℕ) :
    Integrable (fun ω => R.left ω i ^ p) R.law ∧
      ∫ ω, R.left ω i ^ p ∂R.law = R.moment (Finsupp.single i p) 0 := by
  simpa only [powers_single, powers_zero, mul_one] using
    And.intro (R.integrable (Finsupp.single i p) 0) (show R.moment (Finsupp.single i p) 0 =
      ∫ ω, powers (Finsupp.single i p) (R.left ω) * powers 0 (R.right ω) ∂R.law from rfl).symm

theorem Reading.right_moment (i : Fin k) (p : ℕ) :
    Integrable (fun ω => R.right ω i ^ p) R.law ∧
      ∫ ω, R.right ω i ^ p ∂R.law = R.moment 0 (Finsupp.single i p) := by
  simpa only [powers_single, powers_zero, one_mul] using
    And.intro (R.integrable 0 (Finsupp.single i p)) (show R.moment 0 (Finsupp.single i p) =
      ∫ ω, powers 0 (R.left ω) * powers (Finsupp.single i p) (R.right ω) ∂R.law from rfl).symm

theorem Reading.mass : R.moment 0 0 = R.law.real Set.univ := by
  simp [Reading.moment, powers_zero]

theorem sample_of_moment {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω} {Y : Ω → Fin k → ℝ}
    {B : ℝ} {J : ℕ} (hm : ∀ i, Measurable fun ω => Y ω i) (h0 : ∀ᵐ ω ∂m, ∀ i, 0 ≤ Y ω i)
    (h : ∀ i, ∀ p ≤ J, Integrable (fun ω => Y ω i ^ p) m ∧
      ∫ ω, Y ω i ^ p ∂m ≤ B ^ (p + 1) * (p.factorial : ℝ) ^ 2) : Sample B J m Y := by
  refine ⟨hm, fun i => ⟨?_, fun p hp => ?_, fun p hp => ?_⟩⟩
  · exact (ae_map_iff (hm i).aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (h0.mono fun _ hω => hω i)
  · exact (integrable_map_measure (by fun_prop) (hm i).aemeasurable).mpr (h i p hp).1
  · rw [integral_map (hm i).aemeasurable (by fun_prop)]
    exact (h i p hp).2

theorem Reading.sample {B : ℝ} {J : ℕ}
    (h : ∀ i, ∀ p ≤ J, R.moment (Finsupp.single i p) 0 ≤ B ^ (p + 1) * (p.factorial : ℝ) ^ 2 ∧
      R.moment 0 (Finsupp.single i p) ≤ B ^ (p + 1) * (p.factorial : ℝ) ^ 2) :
    Sample B J R.law R.left ∧ Sample B J R.law R.right := by
  refine ⟨sample_of_moment (fun i => (R.meas i).1) (R.half.mono fun _ hω i => (hω i).1)
    fun i p hp => ?_, sample_of_moment (fun i => (R.meas i).2) (R.half.mono fun _ hω i => (hω i).2)
    fun i p hp => ?_⟩
  · exact ⟨(R.left_moment i p).1, (R.left_moment i p).2.le.trans (h i p hp).1⟩
  · exact ⟨(R.right_moment i p).1, (R.right_moment i p).2.le.trans (h i p hp).2⟩

/-- The quadratic form of a polynomial. -/
def Reading.evaluate (P : MvPolynomial (Fin k) ℝ) : ℝ :=
  ∑ d ∈ P.support, ∑ d' ∈ P.support, P.coeff d * P.coeff d' * R.moment d d'

theorem Reading.polynomial (P : MvPolynomial (Fin k) ℝ) :
    Integrable (fun ω => MvPolynomial.eval (R.left ω) P * MvPolynomial.eval (R.right ω) P) R.law ∧
      ∫ ω, MvPolynomial.eval (R.left ω) P * MvPolynomial.eval (R.right ω) P ∂R.law =
        R.evaluate P := by
  let F (d d' : Fin k →₀ ℕ) (ω : R.Space) :=
    P.coeff d * P.coeff d' * (powers d (R.left ω) * powers d' (R.right ω))
  have hi (d d') : Integrable (F d d') R.law := (R.integrable d d').const_mul _
  have hj (d) := integrable_finsetSum P.support fun d' _ => hi d d'
  have he (ω) : MvPolynomial.eval (R.left ω) P * MvPolynomial.eval (R.right ω) P =
      ∑ d ∈ P.support, ∑ d' ∈ P.support, F d d' ω := by
    rw [expand, expand, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun d' _ => by unfold F; ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun d _ => hj d, ?_⟩
  rw [Reading.evaluate, integral_finsetSum _ fun d _ => hj d]
  refine sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ fun d' _ => hi d d']
  exact sum_congr rfl fun d' _ => integral_const_mul _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
