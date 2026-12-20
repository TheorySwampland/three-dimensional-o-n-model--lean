module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Inversion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Local
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Inverting current moments on a fixed set of distinct arrows. The
dominating series depends only on the inverse temperature and the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {B : Type} [Fintype B] {β : ℝ} {Λ : Finset Site}

def observation (j : B ↪ LatticeArrow) (k : B → ℕ) : Set Counts :=
  {m | sample j m = k}

theorem measurable_observation (j : B ↪ LatticeArrow) (k : B → ℕ) :
    MeasurableSet (observation j k) :=
  (measurable_sample j) (measurableSet_singleton k)

theorem volume_falling_le (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (h : sites j ⊆ Λ) (k : B → ℕ) :
    (∫ m, falling (sample j m) k ∂(volume c hβ Λ).toMeasure) ≤ ratePower (fun _ => β/2) k := by
  rw [(volume_falling c hβ j h k).2,spinLaw_moment c β h]
  exact mul_le_of_le_one_right (ratePower_nonneg (fun _ => div_nonneg hβ zero_le_two) k)
    (fourier_le_one _ _ _)

theorem inverse_bound (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (h : sites j ⊆ Λ) (k n : B → ℕ) :
    |inverseKernel k n| * (∫ m, falling (sample j m) (k+n) ∂(volume c hβ Λ).toMeasure) ≤
      weight (fun _ => β/2) k * weight (fun _ => β/2) n :=
  (mul_le_mul_of_nonneg_left (volume_falling_le c hβ j h (k+n)) (abs_nonneg _)).trans_eq
    (abs_inverseKernel_mul _ _ _)

theorem probability_series (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (h : sites j ⊆ Λ) (k : B → ℕ) :
    HasSum (fun n => inverseKernel k n *
      ∫ m, falling (sample j m) (k+n) ∂(volume c hβ Λ).toMeasure)
      ((volume c hβ Λ).toMeasure.real (observation j k)) := by
  classical
  let ρ := (volume c hβ Λ).toMeasure
  let F := fun n m => inverseKernel k n * falling (sample j m) (k+n)
  have hi (n) : Integrable (F n) ρ := (volume_falling c hβ j h (k+n)).1.const_mul _
  have hb : Summable fun n => ∫ m, ‖F n m‖ ∂ρ := by
    let A : B → ℝ := fun _ => β/2
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ ((summable_weight A).mul_left (weight A k))
    intro n
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (falling_nonneg _ _),integral_const_mul]
    exact inverse_bound c hβ j h k n
  have he (m) : (∑' n, F n m) = (observation j k).indicator (1 : Counts → ℝ) m := by
    refine (hasSum_inverseKernel (sample j m) k).tsum_eq.trans ?_
    by_cases hmk : sample j m = k <;> simp [observation,hmk]
  have hs := hasSum_integral_of_summable_integral_norm hi hb
  simp only [he,integral_indicator_one (measurable_observation j k)] at hs
  simpa only [F,integral_const_mul,ρ] using hs

def localMass (c : Colour) (β : ℝ) (j : B ↪ LatticeArrow) (k : B → ℕ) : ℝ :=
  ∑' n, inverseKernel k n * (ratePower (fun _ => β/2) (k+n) *
    (moment (spinState c β) (word j (k+n))).re)

theorem tendsto_probability (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (k : B → ℕ) {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => (volume c hβ (Ω i)).toMeasure.real (observation j k))
      l (𝓝 (localMass c β j k)) := by
  let A : B → ℝ := fun _ => β/2
  let f := fun (i : ι) (n : B → ℕ) => inverseKernel k n *
    ∫ m, falling (sample j m) (k+n) ∂(volume c hβ (Ω i)).toMeasure
  have hb : ∀ᶠ i in l, ∀ n, ‖f i n‖ ≤ weight A k * weight A n := by
    filter_upwards [hΩ (sites j)] with i hi n
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (integral_nonneg fun _ => falling_nonneg _ _)]
    exact inverse_bound c hβ j hi k n
  have ht := tendsto_tsum_of_dominated_convergence (f := f)
    ((summable_weight A).mul_left (weight A k))
    (fun n => (tendsto_falling c hβ j (k+n) hΩ).const_mul (inverseKernel k n)) hb
  exact ht.congr' ((hΩ (sites j)).mono fun _ hi => (probability_series c hβ j hi k).tsum_eq)

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
