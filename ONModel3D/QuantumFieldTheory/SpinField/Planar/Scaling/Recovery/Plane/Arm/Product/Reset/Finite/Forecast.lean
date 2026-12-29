module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Variance
import Mathlib.Tactic.Ring

/-! The conditional average in a reset is the forecast on the common record,
except on rows of zero weight in the conditional product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical (Spacing)
open Finset MeasureTheory
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Collar (predicted)
open scoped Classical

variable (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y) (f : Law.FunctionSpace) (p : Index)

theorem average_rest {x y : Law.Words p} (h : rest (Law.bits a X p) x = rest (Law.bits a X p) y) :
    average a X Y f p x = average a X Y f p y := by
  unfold average
  rw [h]

include hd in
private theorem reference_eq (w : Law.Words p) : Law.reference a X Y p w =
    UniqueCFT.Entropy.weight (Hole.Layer.law p) (rest (Law.bits a X p) w) *
      Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y p) w^2 := by
  rw [Finite.v, Hole.Assembly.single_sq]
  exact Law.splitWeight_factor (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Y p)
    (Law.bits_disjoint a X Y p hd) w

private theorem normal (w : Law.Words p) :
    (∑ y : Law.Words p, if rest (Law.bits a X p) y = rest (Law.bits a X p) w then
      Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y p) y^2 else 0) = 1 := by
  have hD : Disjoint (Law.bits a X p) (Patch.total p \ (Law.bits a X p ∪ Law.bits a Y p)) :=
    disjoint_left.mpr fun k hk hW => (mem_sdiff.mp hW).2 (mem_union_left _ hk)
  have hn : Hole.Project.FiberNormalized (rest (Law.bits a X p))
      (Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y p)) :=
    Hole.Assembly.single_normal (Hole.Layer.law p) (Law.bits_le a X p) sdiff_subset hD
  exact hn (rest (Law.bits a X p) w)

include hd in
/-- Under the conditional product law the average has the same tests as
the function on the record outside the hole. -/
theorem average_test (g : Law.Words p → ℝ)
    (hg : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g x = g y) :
    (∑ w, Law.reference a X Y p w * (g w * average a X Y f p w)) =
      ∑ w, Law.reference a X Y p w * (g w * f p w) := by
  let v (y : Law.Words p) := Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y p) y
  let m (y : Law.Words p) := UniqueCFT.Entropy.weight (Hole.Layer.law p) (rest (Law.bits a X p) y)
  have h₁ (w : Law.Words p) : Law.reference a X Y p w * (g w * average a X Y f p w) =
      ∑ y : Law.Words p, if rest (Law.bits a X p) w = rest (Law.bits a X p) y then
        v w^2 * (m y * g y * (v y^2 * f p y)) else 0 := by
    rw [reference_eq a X Y hd p w, average, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : rest (Law.bits a X p) w = rest (Law.bits a X p) y
    · rw [ite_eq_left h, ite_eq_left h, hg w y h, show UniqueCFT.Entropy.weight (Hole.Layer.law p)
        (rest (Law.bits a X p) w) = m y from congrArg _ h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  simp only [h₁]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = (∑ w : Law.Words p, if rest (Law.bits a X p) w = rest (Law.bits a X p) y then v w^2 else 0) *
        (m y * g y * (v y^2 * f p y)) := by
      rw [sum_mul]
      refine sum_congr rfl fun w _ => ?_
      split_ifs
      · rfl
      · exact (zero_mul _).symm
    _ = _ := by
      rw [normal a X Y p y, one_mul, reference_eq a X Y hd p y]
      ring

private theorem forecast_congr {α : Type} [DecidableEq α] {D A B : Finset α}
    (m : ProbabilityMeasure (α → Bool)) (h : A = B) (hA : A ⊆ D) (hB : B ⊆ D)
    (f : UniqueCFT.Entropy.Pattern D → ℝ) (w : UniqueCFT.Entropy.Pattern D) :
    Hole.Forecast.forecast m hA f (rest A w) = Hole.Forecast.forecast m hB f (rest B w) := by
  subst h
  rfl

private theorem factor_rest {α : Type} [DecidableEq α] {D A : Finset α}
    {g : UniqueCFT.Entropy.Pattern D → ℝ} (hg : ∀ x y, rest A x = rest A y → g x = g y) :
    ∃ k : UniqueCFT.Entropy.Pattern (D \ A) → ℝ, g = k ∘ rest A := by
  refine ⟨fun x => if h : ∃ w, rest A w = x then g h.choose else 0, funext fun w => ?_⟩
  have h : ∃ v, rest A v = rest A w := ⟨w, rfl⟩
  change _ = dite _ _ _
  rw [dite_eq_left h]
  exact (hg _ _ h.choose_spec).symm

theorem predicted_rest {D : Set ℂ} {x y : Law.Words p} (h : rest (Law.bits a D p) x = rest (Law.bits a D p) y) :
    predicted a D f p x = predicted a D f p y := by
  rw [predicted, predicted, h]

theorem rest_mono {A B : Finset Scaling.Equator.Plane.Bit} (hAB : A ⊆ B) {x y : Law.Words p}
    (h : rest A x = rest A y) : rest B x = rest B y := by
  exact funext fun k => congrFun h ⟨k.val, mem_sdiff.mpr
    ⟨(mem_sdiff.mp k.property).1, fun hA => (mem_sdiff.mp k.property).2 (hAB hA)⟩⟩

private theorem forecast_fixed {α : Type} [DecidableEq α] {D A : Finset α}
    (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D) (k : UniqueCFT.Entropy.Pattern (D \ A) → ℝ)
    (w : UniqueCFT.Entropy.Pattern D) :
    UniqueCFT.Entropy.weight μ w * Hole.Forecast.forecast μ hA (k ∘ rest A) (rest A w) =
      UniqueCFT.Entropy.weight μ w * k (rest A w) := by
  have hv := Predict.variance μ hA (k ∘ rest A) k
  have hm (w : UniqueCFT.Entropy.Pattern D) := UniqueCFT.Entropy.weight_nonneg μ w
  have hz : (∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w *
      ((k ∘ rest A) w - k (rest A w))^2) = 0 := sum_eq_zero fun w _ => by
    rw [Function.comp_apply, sub_self, zero_pow two_ne_zero, mul_zero]
  have h₁ : 0 ≤ ∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w *
      ((k ∘ rest A) w - Hole.Forecast.forecast μ hA (k ∘ rest A) (rest A w))^2 :=
    sum_nonneg fun w _ => mul_nonneg (hm w) (sq_nonneg _)
  have h₂ : 0 ≤ ∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w *
      (Hole.Forecast.forecast μ hA (k ∘ rest A) (rest A w) - k (rest A w))^2 :=
    sum_nonneg fun w _ => mul_nonneg (hm w) (sq_nonneg _)
  rw [hz] at hv
  have h₀ := (sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (hm w) (sq_nonneg _)).mp
    (le_antisymm (by linarith only [hv, h₁, h₂]) h₂) w (mem_univ w)
  rcases mul_eq_zero.mp h₀ with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)]

private theorem split_test {α : Type} [DecidableEq α] {D A B : Finset α} (μ : ProbabilityMeasure (α → Bool))
    (hAB : A ∪ B ⊆ D) (hd : Disjoint A B) (f g : UniqueCFT.Entropy.Pattern D → ℝ)
    (hf : ∀ x y, rest B x = rest B y → f x = f y) (hg : ∀ x y, rest A x = rest A y → g x = g y) :
    (∑ w, Law.splitWeight μ A B w * (g w * Hole.Forecast.forecast μ hAB f (rest (A ∪ B) w))) =
      ∑ w, Law.splitWeight μ A B w * (g w * f w) := by
  let q (w : UniqueCFT.Entropy.Pattern D) := Hole.Forecast.forecast μ hAB f (rest (A ∪ B) w)
  have hq : ∀ x y, rest B x = rest B y → q x = q y := fun x y h =>
    congrArg (Hole.Forecast.forecast μ hAB f) (funext fun k => congrFun h ⟨k.val, mem_sdiff.mpr
      ⟨(mem_sdiff.mp k.property).1, fun hB => (mem_sdiff.mp k.property).2 (mem_union_right _ hB)⟩⟩)
  obtain ⟨F, hF⟩ := factor_rest hf
  obtain ⟨K, hK⟩ := factor_rest hg
  obtain ⟨Q, hQ⟩ := factor_rest hq
  have h₁ := Predict.resample μ hAB hd F K
  have h₂ := Predict.resample μ hAB hd Q K
  rw [← hF, ← hK] at h₁
  rw [← hQ, ← hK] at h₂
  have hl : (∑ w, Law.splitWeight μ A B w * (Q (rest B w) * K (rest A w))) =
      ∑ w, Law.splitWeight μ A B w * (F (rest B w) * K (rest A w)) := by
    refine h₂.trans (Eq.trans (sum_congr rfl fun w _ => ?_) h₁.symm)
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) (forecast_fixed μ hAB (Hole.Forecast.forecast μ hAB f) w)
  refine Eq.trans (sum_congr rfl fun w _ => ?_) (hl.trans (sum_congr rfl fun w _ => ?_))
  · rw [show Hole.Forecast.forecast μ hAB f (rest (A ∪ B) w) = Q (rest B w) from congrFun hQ w,
      show g w = K (rest A w) from congrFun hK w, mul_comm (K _)]
  · rw [show f w = F (rest B w) from congrFun hF w, show g w = K (rest A w) from congrFun hK w, mul_comm (K _)]

include hd in
theorem predicted_test (hf : ∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → f p x = f p y)
    (g : Law.Words p → ℝ) (hg : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g x = g y) :
    (∑ w, Law.reference a X Y p w * (g w * predicted a (X ∪ Y) f p w)) =
      ∑ w, Law.reference a X Y p w * (g w * f p w) := by
  have hXY := union_subset (Law.bits_le a X p) (Law.bits_le a Y p)
  refine Eq.trans (sum_congr rfl fun w _ => ?_)
    (split_test (Hole.Layer.law p) hXY (Law.bits_disjoint a X Y p hd) (f p) g hf hg)
  rw [predicted]
  exact congrArg (fun s => Law.reference a X Y p w * (g w * s))
    (forecast_congr (Hole.Layer.law p) (Law.bits_union a X Y p) (Law.bits_le a (X ∪ Y) p) hXY (f p) w)

include hd in
theorem average_predicted (hf : ∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → f p x = f p y)
    (w : Law.Words p) :
    average a X Y f p w * √(Law.reference a X Y p w) =
      predicted a (X ∪ Y) f p w * √(Law.reference a X Y p w) := by
  let g (w : Law.Words p) := average a X Y f p w - predicted a (X ∪ Y) f p w
  have hg : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g x = g y := fun x y h =>
    congrArg₂ (· - ·) (average_rest a X Y f p h)
      (predicted_rest a f p (rest_mono p (by rw [Law.bits_union]; exact subset_union_left) h))
  have h := (average_test a X Y hd f p g hg).trans (predicted_test a X Y hd f p hf g hg).symm
  have hz : (∑ w, Law.reference a X Y p w * g w^2) = 0 := by
    rw [← sub_eq_zero.mpr h, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have hw := (sum_eq_zero_iff_of_nonneg fun w _ =>
    mul_nonneg (Law.reference_nonneg a X Y p w) (sq_nonneg _)).mp hz w (mem_univ w)
  rcases mul_eq_zero.mp hw with h | h
  · rw [h, Real.sqrt_zero, mul_zero, mul_zero]
  · rw [sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
