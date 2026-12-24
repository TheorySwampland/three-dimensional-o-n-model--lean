module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Instances.Real.Lemmas
public import ONModel3D.Definition
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Functions of two tables of signs that read finitely many sites. Their integrals
are finite sums, so they may be differentiated in a parameter without any
domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open scoped Classical

/-- The signs of both colours. -/
abbrev Tables : Type := (Site → Bool) × (Site → Bool)

/-- A function of the signs at the sites of `A`. -/
def Reads {β : Type*} (A : Finset Site) (f : Tables → β) : Prop :=
  ∀ p q : Tables, (∀ x ∈ A, p.1 x = q.1 x ∧ p.2 x = q.2 x) → f p = f q

variable {A D : Finset Site} {f g : Tables → ℝ}

theorem Reads.mono {β : Type*} {f : Tables → β} (h : Reads A f) (hA : A ⊆ D) : Reads D f :=
  fun p q hp => h p q fun x hx => hp x (hA hx)

theorem Reads.comp {β γ : Type*} {f : Tables → β} (h : Reads A f) (F : β → γ) :
    Reads A fun p => F (f p) := fun p q hp => congrArg F (h p q hp)

theorem Reads.map₂ {β γ δ : Type*} {f : Tables → β} {g : Tables → γ} (hf : Reads A f)
    (hg : Reads A g) (F : β → γ → δ) : Reads A fun p => F (f p) (g p) :=
  fun p q hp => congrArg₂ F (hf p q hp) (hg p q hp)

theorem Reads.sum {ι : Type*} (S : Finset ι) {f : ι → Tables → ℝ} (h : ∀ i ∈ S, Reads A (f i)) :
    Reads A fun p => ∑ i ∈ S, f i p :=
  fun p q hp => Finset.sum_congr rfl fun i hi => h i hi p q hp

/-- The values of both tables on a finite set. -/
def values (A : Finset Site) (p : Tables) : (↥A → Bool) × (↥A → Bool) :=
  (fun i => p.1 i.val, fun i => p.2 i.val)

/-- Tables with given values on a finite set. -/
def fill (c : (↥A → Bool) × (↥A → Bool)) : Tables :=
  (fun x => if h : x ∈ A then c.1 ⟨x, h⟩ else true, fun x => if h : x ∈ A then c.2 ⟨x, h⟩ else true)

theorem Reads.fill_values {β : Type*} {f : Tables → β} (h : Reads A f) (p : Tables) :
    f (fill (values A p)) = f p := by
  refine h _ _ fun x hx => ?_
  simp [fill, values, hx]

theorem continuous_values (A : Finset Site) : Continuous (values A) :=
  (continuous_pi fun i => (continuous_apply i.val).comp continuous_fst).prodMk
    (continuous_pi fun i => (continuous_apply i.val).comp continuous_snd)

theorem Reads.continuous (h : Reads A f) : Continuous f := by
  have : f = (fun c => f (fill c)) ∘ values A := funext fun p => (h.fill_values p).symm
  rw [this]
  exact continuous_of_discreteTopology.comp (continuous_values A)

theorem Reads.exists_bound (h : Reads A f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |f p| ≤ B := by
  refine ⟨∑ c, |f (fill (A := A) c)|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p => ?_⟩
  rw [← h.fill_values p]
  exact Finset.single_le_sum (f := fun c => |f (fill (A := A) c)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (values A p))

variable (R : Measure Tables) [IsFiniteMeasure R]

theorem Reads.integrable (h : Reads A f) : Integrable f R := by
  obtain ⟨B, _, hB⟩ := h.exists_bound
  exact Integrable.of_bound h.continuous.aestronglyMeasurable B (ae_of_all _ hB)

theorem Reads.integral_eq (h : Reads A f) :
    ∫ p, f p ∂R = ∑ c, f (fill (A := A) c) * R.real (values A ⁻¹' {c}) := by
  have hm := (continuous_values A).measurable
  have h1 : ∫ p, f p ∂R = ∫ c, f (fill c) ∂(R.map (values A)) := by
    rw [integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p => (h.fill_values p).symm)
  rw [h1, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton c), smul_eq_mul, mul_comm]

/-- Differentiation under the integral for functions of finitely many signs. -/
theorem hasDerivAt_integral {F : ℝ → Tables → ℝ} {F' : Tables → ℝ} {θ : ℝ}
    (h : ∀ t, Reads A (F t)) (hd : ∀ p, HasDerivAt (fun t => F t p) (F' p) θ) :
    HasDerivAt (fun t => ∫ p, F t p ∂R) (∫ p, F' p ∂R) θ := by
  have h' : Reads A F' := fun p q hp => by
    have h1 : (fun t => F t p) = fun t => F t q := funext fun t => h t p q hp
    have h2 := hd p
    rw [h1] at h2
    exact h2.unique (hd q)
  rw [h'.integral_eq R]
  simp only [fun t => (h t).integral_eq R]
  exact HasDerivAt.fun_sum fun c _ => (hd _).mul_const _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
