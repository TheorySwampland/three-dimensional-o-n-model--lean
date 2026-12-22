module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Total
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Holding the active vertex until its next step. Work on the
unit cube of remaining squared radii, including zero radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path

open Filter MeasureTheory
open scoped Topology ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {T F H : I → (I → ℝ) → ℝ} {q : I → ℝ}

def rate (g : Bridge.Graph I E) (T F : I → (I → ℝ) → ℝ) (i : I) (q : I → ℝ) :=
  T i q + ∑ j, g.jump i j * F j q

def next (g : Bridge.Graph I E) (T F : I → (I → ℝ) → ℝ) (i : I) (q : I → ℝ) :=
  ∫ t in (0:ℝ)..q i, rate g T F i (Function.update q i t)

def Regular (F : I → (I → ℝ) → ℝ) : Prop :=
  (∀ i, Continuous (F i)) ∧ (∀ i q, 0 ≤ q → q ≤ 1 → 0 ≤ F i q)

def Le (F H : I → (I → ℝ) → ℝ) : Prop := ∀ i q, 0 ≤ q → q ≤ 1 → F i q ≤ H i q

omit [Fintype I] in
theorem update_cont (i : I) :
    Continuous (fun p : (I → ℝ) × ℝ => Function.update p.1 i p.2) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = i
  · simpa only [h,Function.update_self] using continuous_snd (X := I → ℝ) (Y := ℝ)
  simp only [Function.update_of_ne h]
  exact (continuous_apply _).comp continuous_fst

omit [Fintype I] in
theorem along {f : (I → ℝ) → ℝ} (h : Continuous f) (i : I) (q : I → ℝ) :
    Continuous (fun t => f (Function.update q i t)) :=
  h.comp ((update_cont i).comp (continuous_const.prodMk continuous_id))

theorem continuous_rate (g : Bridge.Graph I E) (ht : ∀ i, Continuous (T i))
    (hf : ∀ i, Continuous (F i)) (i : I) : Continuous (rate g T F i) :=
  (ht _).add (continuous_finsetSum _ fun j _ => continuous_const.mul (hf j))

theorem continuous_next (g : Bridge.Graph I E) (ht : ∀ i, Continuous (T i))
    (hf : ∀ i, Continuous (F i)) (i : I) : Continuous (next g T F i) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun q t => rate g T F i (Function.update q i t))
    ((continuous_rate g ht hf i).comp (update_cont i)) (continuous_apply i)

theorem Regular.rate (ht : Regular T) (hf : Regular F) (g : Bridge.Graph I E) :
    Regular (Path.rate g T F) :=
  ⟨continuous_rate g ht.1 hf.1,fun _ q h₀ h₁ => add_nonneg (ht.2 _ _ h₀ h₁)
    (Finset.sum_nonneg fun j _ => mul_nonneg (g.jump_nonneg _ _) (hf.2 j q h₀ h₁))⟩

omit [Fintype I] in
theorem inside {i : I} {t : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (ht : t ∈ Set.Icc 0 (q i)) :
    0 ≤ Function.update q i t ∧ Function.update q i t ≤ 1 := by
  constructor <;> intro j <;> by_cases hj : j = i
  · rw [hj,Function.update_self]; exact ht.1
  · rw [Function.update_of_ne hj]; exact h₀ _
  · rw [hj,Function.update_self]; exact ht.2.trans (h₁ i)
  rw [Function.update_of_ne hj]; exact h₁ _

theorem Regular.next (ht : Regular T) (hf : Regular F) (g : Bridge.Graph I E) :
    Regular (Path.next g T F) := by
  refine ⟨continuous_next g ht.1 hf.1,fun i q h₀ h₁ => ?_⟩
  apply intervalIntegral.integral_nonneg (show 0 ≤ q i from h₀ i)
  intro t hp
  exact (ht.rate hf g).2 _ _ (inside h₀ h₁ hp).1 (inside h₀ h₁ hp).2

theorem next_mono (g : Bridge.Graph I E) (ht : Regular T) (hf : Regular F) (hh : Regular H)
    (hle : Le F H) : Le (next g T F) (next g T H) := by
  intro i q h₀ h₁
  apply intervalIntegral.integral_mono_on (show 0 ≤ q i from h₀ i)
    ((along ((ht.rate hf g).1 i) i q).intervalIntegrable ..)
    ((along ((ht.rate hh g).1 i) i q).intervalIntegrable ..)
  intro t hx
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hle _ _ (inside h₀ h₁ hx).1 (inside h₀ h₁ hx).2)
      (g.jump_nonneg i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path
end
