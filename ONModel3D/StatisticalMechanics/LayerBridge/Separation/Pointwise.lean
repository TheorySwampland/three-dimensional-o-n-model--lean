module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuous density comparison at arbitrary endpoints, including the
diagonal, as in os/vector/bridge.md, lines 97–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] [ρ.IsOpenPosMeasure]

theorem pointwise_le_single (p q : C(X, ℝ))
    (h : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) →
      (∫ x, f x * p x ∂ρ) ≤ ∫ x, f x * q x ∂ρ) (x : X) : p x ≤ q x := by
  by_contra! hx
  let f : C(X, ℝ) := ⟨fun y => max (p y - q y) 0,
    (p.continuous.sub q.continuous).max continuous_const⟩
  have hf (y : X) : 0 ≤ f y := le_max_right _ _
  have hn (y : X) : 0 ≤ f y * p y - f y * q y := by
    rw [← mul_sub]
    by_cases hy : p y - q y ≤ 0
    · rw [show f y = 0 from max_eq_right hy, zero_mul]
    exact mul_nonneg (hf y) (le_of_not_ge hy)
  have hp : f x * p x - f x * q x ≠ 0 := by
    rw [← mul_sub, show f x = p x - q x from max_eq_left (sub_nonneg.mpr hx.le)]
    exact (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hx)).ne'
  have hc := (f.continuous.mul p.continuous).sub (f.continuous.mul q.continuous)
  have hi := integral_pos_of_integrable_nonneg_ne_zero (μ := ρ)
    (f := fun y => f y * p y - f y * q y) hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) hn hp
  rw [integral_sub (f := fun y => f y * p y) (g := fun y => f y * q y)
    ((f.continuous.mul p.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((f.continuous.mul q.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))] at hi
  exact (not_lt_of_ge (h f hf)) (sub_pos.mp hi)

private noncomputable def integrateLast {Y : Type} [TopologicalSpace Y]
    [FirstCountableTopology Y] [LocallyCompactSpace Y]
    (p : C(Y × X, ℝ)) (l : C(X, ℝ)) : C(Y, ℝ) :=
  ⟨fun y => ∫ z, l z * p (y, z) ∂ρ, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ρ)
        (f := fun y z => l z * p (y, z))
        ((l.continuous.comp continuous_snd).mul p.continuous) isCompact_univ⟩

variable [SecondCountableTopology X] [T2Space X]

theorem pointwise_le_pair (p q : C(X × X, ℝ))
    (h : ∀ f g : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∫ x, ∫ y, f x * g y * p (x, y) ∂ρ ∂ρ) ≤
        ∫ x, ∫ y, f x * g y * q (x, y) ∂ρ ∂ρ) (x y : X) : p (x, y) ≤ q (x, y) := by
  let slice (u : C(X × X, ℝ)) : C(X, ℝ) :=
    ⟨fun t => u (x, t), u.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine pointwise_le_single ρ (slice p) (slice q) (fun g hg => ?_) y
  refine pointwise_le_single ρ (integrateLast ρ p g) (integrateLast ρ q g)
    (fun f hf => ?_) x
  simpa only [integrateLast, ContinuousMap.coe_mk, mul_assoc, integral_const_mul] using h f g hf hg

theorem pointwise_le (p q : C(X × X × X, ℝ))
    (h : ∀ f g l : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ l x) →
      (∫ x, ∫ y, ∫ z, f x * g y * l z * p (x, y, z) ∂ρ ∂ρ ∂ρ) ≤
        ∫ x, ∫ y, ∫ z, f x * g y * l z * q (x, y, z) ∂ρ ∂ρ ∂ρ)
    (x y z : X) : p (x, y, z) ≤ q (x, y, z) := by
  let slice (u : C(X × X × X, ℝ)) : C(X, ℝ) :=
    ⟨fun t => u (x, y, t), u.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  let group (u : C(X × X × X, ℝ)) : C((X × X) × X, ℝ) :=
    ⟨fun t => u (t.1.1, t.1.2, t.2), u.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  refine pointwise_le_single ρ (slice p) (slice q) (fun l hl => ?_) z
  refine pointwise_le_pair ρ (integrateLast ρ (group p) l) (integrateLast ρ (group q) l)
    (fun f g hf hg => ?_) x y
  simpa only [integrateLast, group, ContinuousMap.coe_mk, mul_assoc, integral_const_mul] using
    h f g l hf hg hl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
