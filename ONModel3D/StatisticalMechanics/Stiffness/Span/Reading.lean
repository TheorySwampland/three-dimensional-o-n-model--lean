module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Descent
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Measure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The heights of an environment, at zero field in infinite volume or with
positive signs outside a region, and the weights read from them. They are
measurable, they only read the environment, and where they are positive their
logarithms fall along the lattice as required by the detours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Color (amplitude height plusBox shade cover)
open Directional (adjacent)
open Local (single)
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {Λ : Finset Site} {i z : Site} {a : Site → ℝ}

/-- The mean of a coordinate in a region, or in infinite volume for `none`. -/
def lifted (β : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (z : Site) : ℝ :=
  a z * ∫ ω, sign (ω z) ∂(single β 0 v a).toMeasure

theorem lifted_none (β : ℝ) (a : Site → ℝ) : lifted β none a = height β 0 a := rfl

theorem lifted_some (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) :
    lifted β (some Λ) a = raised β Λ a := by
  funext z
  rw [lifted, Local.integral_some _ _ _ _ (Frozen.continuous_sign z), raised]

theorem measurable_lifted (hβ : 0 ≤ β) (v : Option (Finset Site)) (u : SpinSpace N) (z : Site) :
    Measurable fun η : SpinConfiguration N => lifted β v (amplitude u η) z :=
  (Local.measurable_amplitude u z).mul (Local.measurable_single hβ 0 v u (Frozen.continuous_sign z))

theorem measurable_weight (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Site → ℝ}
    (hX : ∀ z, Measurable fun ω => X ω z) (hY : ∀ z, Measurable fun ω => Y ω z) (i : Site) :
    Measurable fun ω => weight β (X ω) (Y ω) n i := by
  simp only [weight_eq]
  exact ((surplus_shape hn i).measurable (fun z _ => hX z) fun z _ => hY z).const_add 1

theorem measurable_cost (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (i : Site) :
    Measurable (cost β E n i) :=
  measurable_weight hn (measurable_lifted hβ none E.p) (measurable_lifted hβ none E.q) i

theorem measurable_raisedCost (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (Λ : Finset Site)
    (i : Site) : Measurable (raisedCost β E n Λ i) := by
  have h := measurable_weight (β := β) hn (measurable_lifted hβ (some Λ) E.p)
    (measurable_lifted hβ (some Λ) E.q) i
  simp only [lifted_some] at h
  exact h

theorem cost_cover (β : ℝ) (E : Axes N) (n : ℕ) (i : Site) (σ : SpinConfiguration N) :
    cost β E n i (cover E σ) = cost β E n i σ := by
  rw [cost, cost, Color.amplitude_p_cover, Color.amplitude_q_cover]

theorem shade_eq (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    (shade E ν).toMeasure = ν.toMeasure.map (cover E) := rfl

/-- A property of almost every environment holds at almost every configuration. -/
theorem ae_cover {P : SpinConfiguration N → Prop} (h : ∀ᵐ η ∂(shade E ν).toMeasure, P η) :
    ∀ᵐ σ ∂ν.toMeasure, P (cover E σ) :=
  ae_of_ae_map (Color.continuous_cover E).measurable.aemeasurable h

theorem real_shade {A : Set (SpinConfiguration N)} (hA : MeasurableSet A) :
    (shade E ν).toMeasure.real A = ν.toMeasure.real (cover E ⁻¹' A) := by
  rw [shade_eq, map_measureReal_apply (Color.continuous_cover E).measurable hA]

/-- The logarithmic step of the heights. -/
theorem falls_height (hβ : 0 < β) (ha : ∀ z, a z ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ z, 0 < height β 0 a z) :
    Falls (-Real.log (Real.tanh β)) (fun z => -Real.log (a z))
      fun z => -Real.log (height β 0 a z) := by
  have ha0 (z) : 0 < a z :=
    lt_of_le_of_ne (ha z).1 fun h => (hx z).ne' (by rw [height, ← h, zero_mul])
  have ht : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)
  refine ⟨fun z => neg_nonneg.mpr (Real.log_nonpos (ha z).1 (ha z).2),
    fun z => neg_nonneg.mpr (Real.log_nonpos (hx z).le
      ((Color.height_le (fun z => (ha z).1) z).trans (ha z).2)), fun z w hw => ?_⟩
  have h1 := Color.height_neighbour hβ.le le_rfl ha hw
  have h2 := Real.log_le_log (mul_pos (mul_pos ht (pow_pos (ha0 z) 2)) (hx w)) h1
  rw [Real.log_mul (mul_pos ht (pow_pos (ha0 z) 2)).ne' (hx w).ne',
    Real.log_mul ht.ne' (pow_pos (ha0 z) 2).ne', Real.log_pow] at h2
  push_cast at h2
  linarith only [h2]

theorem tanh_cost_nonneg (hβ : 0 < β) : 0 ≤ -Real.log (Real.tanh β) := by
  refine neg_nonneg.mpr (Real.log_nonpos ?_ ?_)
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ.le) (Real.cosh_pos β).le
  · rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos β)]
    exact (Real.sinh_lt_cosh β).le

theorem amplitude_mem_p (E : Axes N) (η : SpinConfiguration N) (z : Site) :
    amplitude E.p η z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Local.amplitude_nonneg _ _ _, Local.amplitude_le_one E.norm_p _ _⟩

theorem amplitude_mem_q (E : Axes N) (η : SpinConfiguration N) (z : Site) :
    amplitude E.q η z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Local.amplitude_nonneg _ _ _, Local.amplitude_le_one E.norm_q _ _⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
