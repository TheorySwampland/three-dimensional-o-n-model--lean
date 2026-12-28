module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Positive
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Folded words with a factor that ignores the switches

A function of the products over mirror pairs is unchanged when the two spins
of a pair are interchanged or a component changes sign on both. A nonnegative
factor of this kind keeps the mean of a folded word nonnegative. Squares of
such factors give a Cauchy inequality with the folded word as weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T X G Q : Observable}

/-- No independent action at the mirror pairs changes the value. -/
def Invariant (G : Observable) : Prop :=
  ∀ (g : Switch) (n : ℕ) (ω : SpinConfiguration 2), G (g.stage n ω) = G ω

theorem Invariant.comp (h : Invariant G) (f : ℝ → ℝ) : Invariant (f ∘ G) :=
  fun g n ω => congrArg f (h g n ω)

theorem Invariant.mul (h : Invariant G) (h' : Invariant Q) : Invariant (G * Q) :=
  fun g n ω => congrArg₂ (· * ·) (h g n ω) (h' g n ω)

theorem Invariant.smul (h : Invariant G) (a : ℝ) : Invariant (a • G) :=
  fun g n ω => congrArg (a * ·) (h g n ω)

theorem Invariant.one : Invariant 1 := fun _ _ _ => rfl

theorem Invariant.sum {ι : Type*} {s : Finset ι} {f : ι → Observable}
    (h : ∀ i ∈ s, Invariant (f i)) : Invariant (∑ i ∈ s, f i) := fun g n ω => by
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi g n ω

theorem Invariant.prod {ι : Type*} {s : Finset ι} {f : ι → Observable}
    (h : ∀ i ∈ s, Invariant (f i)) : Invariant (∏ i ∈ s, f i) := fun g n ω => by
  rw [Finset.prod_apply, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i hi => h i hi g n ω

/-- The product of one component over a mirror pair. -/
def overlap (i : Fin 2) (x : Site) : Observable := leg i x * leg i (M x)

theorem overlap_continuous (i : Fin 2) (x : Site) : Continuous (overlap i x) :=
  (continuous_leg i x).mul (continuous_leg i (M x))

theorem overlap_invariant (i : Fin 2) (x : Site) : Invariant (overlap i x) := by
  intro g n ω
  by_cases hx : x ∈ box n
  · have h (y : Site) (hy : y ∈ box n) : leg i y (g.stage n ω) =
        g.coefficient y i * leg i (g.image y) ω := by
      rw [← g.apply_leg]
      simp [leg, Switch.stage, hy]
    have hc : g.coefficient (M x) i = g.coefficient x i := by simp [Switch.coefficient]
    have hs : g.coefficient x i * g.coefficient x i = 1 := by
      unfold Switch.coefficient
      split <;> norm_num
    change leg i x (g.stage n ω) * leg i (M x) (g.stage n ω) = leg i x ω * leg i (M x) ω
    rw [h x hx, h (M x) (M_mem.mpr hx), hc, g.image_M, mul_mul_mul_comm, hs, one_mul]
    unfold Switch.image
    split
    · rw [M_M, mul_comm]
    · rfl
  · simp [overlap, leg, Switch.stage, M_mem, hx]

private theorem integrable_fill {F : Observable} (hF : Continuous F) (n : ℕ) :
    Integrable (fun η => F (fill n η)) (reference 2 (box n)) :=
  (hF.comp (continuous_fill _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem monomial_nonneg (h : Monomial X) (hG : Continuous G) (hi : Invariant G) (h₀ : 0 ≤ G)
    (n : ℕ) : 0 ≤ ∫ η, X (fill n η) * G (fill n η) ∂reference 2 (box n) := by
  by_cases hm : (∫ η, X (fill n η) * G (fill n η) ∂reference 2 (box n)) = 0
  · exact hm.ge
  refine integral_nonneg fun η => ?_
  let g := align (fill n η)
  obtain ⟨a, ha⟩ := h.stage g n
  have he := g.integral_stage (h.continuous.mul hG) n
  have hr (σ : SpinConfiguration 2) : (X * G) (g.stage n σ) = a * (X σ * G σ) := by
    rw [Pi.mul_apply, ha, hi g n σ, mul_assoc]
  simp_rw [hr, integral_const_mul] at he
  have ha' : a = 1 := (mul_right_cancel₀ hm) (he.trans (one_mul _).symm)
  have hp := h.aligned η
  rw [ha, ha', one_mul] at hp
  exact mul_nonneg hp (h₀ _)

theorem positive_nonneg (h : Positive X) (hG : Continuous G) (hi : Invariant G) (h₀ : 0 ≤ G)
    (n : ℕ) : 0 ≤ ∫ η, X (fill n η) * G (fill n η) ∂reference 2 (box n) := by
  have hI {Y : Observable} (hy : Positive Y) :
      Integrable (fun η => Y (fill n η) * G (fill n η)) (reference 2 (box n)) :=
    integrable_fill (hy.continuous.mul hG) n
  induction h with
  | basic h => exact monomial_nonneg h hG hi h₀ n
  | smul ha _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    exact mul_nonneg ha ih
  | add hf hg ih il =>
    simp only [Pi.add_apply, add_mul, integral_add (hI hf) (hI hg)]
    exact add_nonneg ih il

theorem finite_nonneg (h : Positive X) (hG : Continuous G) (hi : Invariant G) (h₀ : 0 ≤ G)
    (n : ℕ) : 0 ≤ ∫ ω, X ω * G ω ∂(volumeLaw betaChi (box n) 0 (exterior 0)).toMeasure := by
  let F : C(SpinConfiguration 2, ℝ) := ⟨X * G, h.continuous.mul hG⟩
  change 0 ≤ ∫ ω, F ω ∂(volumeLaw betaChi (box n) 0 (exterior 0)).toMeasure
  rw [integral_volumeLaw, finiteExpectation]
  refine div_nonneg ?_ (partition_pos (N := 2) betaChi (box n) 0).le
  simp_rw [weight_exp]
  have hc : Continuous (fill n) := continuous_fill _ _
  refine integral_mul_exp_nonneg ((h.continuous.mul hG).comp hc)
    ((exponent_positive n).continuous.comp hc) fun k => ?_
  refine (positive_nonneg (h.mul ((exponent_positive n).pow k)) hG hi h₀ n).trans_eq ?_
  refine integral_congr_ae (.of_forall fun η => ?_)
  change X (fill n η) * exponent n (fill n η) ^ k * G (fill n η) =
    X (fill n η) * G (fill n η) * exponent n (fill n η) ^ k
  ring

/-- Positivity in the infinite free state. -/
theorem integral_nonneg (hν : IsFreeBoundaryState betaChi ν) (h : Positive X)
    (hG : Continuous G) (hi : Invariant G) (h₀ : 0 ≤ G) : 0 ≤ ∫ ω, X ω * G ω ∂ν.toMeasure := by
  have ht := (isFreeBoundaryState_iff_tendsto betaChi ν (fun _ => exterior 0)).mp hν
  let F : C(SpinConfiguration 2, ℝ) := ⟨X * G, h.continuous.mul hG⟩
  exact ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp ht)
    (.of_forall (fun n => finite_nonneg h hG hi h₀ n))

/-- A folded word acts as a positive weight on the invariant functions. -/
theorem square_le (hν : IsFreeBoundaryState betaChi ν) (h : Positive T) (hQ : Continuous Q)
    (hi : Invariant Q) : (∫ ω, T ω * Q ω ∂ν.toMeasure) ^ 2 ≤
      (∫ ω, T ω ∂ν.toMeasure) * ∫ ω, T ω * Q ω ^ 2 ∂ν.toMeasure := by
  have hI {F : Observable} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hT := h.continuous
  have hp (t : ℝ) : 0 ≤ (∫ ω, T ω * Q ω ^ 2 ∂ν.toMeasure) * (t * t) +
      2 * (∫ ω, T ω * Q ω ∂ν.toMeasure) * t + ∫ ω, T ω ∂ν.toMeasure := by
    have hq := integral_nonneg hν h (G := fun ω => (1 + t * Q ω) ^ 2)
      ((continuous_const.add (continuous_const.mul hQ)).pow 2)
      (hi.comp fun s => (1 + t * s) ^ 2) fun ω => sq_nonneg _
    refine hq.trans_eq ?_
    have he (ω : SpinConfiguration 2) : T ω * (1 + t * Q ω) ^ 2 =
        T ω * Q ω ^ 2 * (t * t) + (T ω * Q ω * (2 * t) + T ω) := by ring
    simp only [he]
    have h₂ : Integrable (fun ω => T ω * Q ω ^ 2 * (t * t)) ν.toMeasure :=
      hI ((hT.mul (hQ.pow 2)).mul continuous_const)
    have h₁ : Integrable (fun ω => T ω * Q ω * (2 * t)) ν.toMeasure :=
      hI ((hT.mul hQ).mul continuous_const)
    have hs : Integrable (fun ω => T ω * Q ω * (2 * t) + T ω) ν.toMeasure := h₁.add (hI hT)
    rw [integral_add h₂ hs, integral_add h₁ (hI hT), integral_mul_const, integral_mul_const]
    ring
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
