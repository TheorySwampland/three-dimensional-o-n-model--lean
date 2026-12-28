module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Reading
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! Passage from the two-radius angular potential to the averaged
fixed-angle observation. The labels may be coupled and the spacing
threshold may depend on the angle. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] {Ω : Type*} [MeasurableSpace Ω]
  {Y : ℝ → X} {K : Set X} {S : ℝ → X → X} {m δ : X → ℝ}
  {M : ℕ → ℝ → ℝ} {V : ℕ → ℝ → ℝ → ℝ}

/-- The compact-label limit at fixed aperture, followed by shrinking
the aperture. Both labels use the same realization of the field. -/
def PairLimit (Y : ℝ → X) (K : Set X) (S : ℝ → X → X) (m : X → ℝ)
    (V : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (t : ℕ → ℝ) (P : X), P ∈ K → Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∀ A ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
        |V k (t i + x) (t i + y) - (m (S x P) + m (S y P)) / 2| < ε

/-- The table is the average over a fixed distribution of two labels.
Only sufficiently late readings on each sufficiently fine table enter. -/
structure LabelAverage (V : ℕ → ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ)
    (ρ : Measure Ω) (x y : Ω → ℝ) (R : ℝ) : Prop where
  left : Measurable x
  right : Measurable y
  support : ∀ᵐ z ∂ρ, |x z| ≤ R ∧ |y z| ≤ R
  average : ∀ᶠ k in atTop, ∀ᶠ s in atTop,
    Integrable (fun z => V k (s + x z) (s + y z)) ρ ∧
    M k s = ∫ z, V k (s + x z) (s + y z) ∂ρ

variable {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}

/-- Integrability and comparison of the limiting average follow from
monotonicity in time, without continuity in the limiting field. -/
private theorem average_bound (h : LabelAverage V M ρ x y R) {f : ℝ → ℝ} (hf : Monotone f)
    (u : ℝ) :
    let g := fun z => (f (u + x z) + f (u + y z)) / 2
    Integrable g ρ ∧ f (u - R) ≤ ∫ z, g z ∂ρ ∧ (∫ z, g z ∂ρ) ≤ f (u + R) := by
  intro g
  have hband : ∀ᵐ z ∂ρ, f (u - R) ≤ g z ∧ g z ≤ f (u + R) := by
    filter_upwards [h.support] with z hz
    have bound (v : ℝ) (hv : |v| ≤ R) :
        f (u - R) ≤ f (u + v) ∧ f (u + v) ≤ f (u + R) :=
      ⟨hf (by linarith only [(abs_le.mp hv).1]), hf (by linarith only [(abs_le.mp hv).2])⟩
    obtain ⟨hl, hr⟩ := bound (x z) hz.1
    obtain ⟨hl', hr'⟩ := bound (y z) hz.2
    unfold g
    exact ⟨by linarith only [hl, hl'], by linarith only [hr, hr']⟩
  have hg : Integrable g ρ := by
    have hm : Measurable g :=
      ((hf.measurable.comp (measurable_const.add h.left)).add
        (hf.measurable.comp (measurable_const.add h.right))).div_const _
    refine Integrable.of_bound hm.aestronglyMeasurable (max |f (u - R)| |f (u + R)|) ?_
    filter_upwards [hband] with z hz
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans hz.1), hz.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  refine ⟨hg, ?_, ?_⟩
  · simpa using integral_mono_ae (integrable_const (f (u - R))) hg (hband.mono fun _ h' => h'.1)
  · simpa using integral_mono_ae hg (integrable_const (f (u + R))) (hband.mono fun _ h' => h'.2)

/-- The comparison of the two actual radii is uniform on the compact
label set, so averaging preserves the order of the two limits. -/
theorem PairLimit.angular (h : PairLimit Y K S m V) (hi : Increment K S m δ)
    (ha : LabelAverage V M ρ x y R) : AngularLimit Y K S m M := by
  refine ⟨R, ?_⟩
  intro t P hP ht hY u
  obtain ⟨hg, hl, hr⟩ := average_bound ha (hi.monotone hP) u
  refine ⟨_, ?_, hl, hr⟩
  intro ε hε
  filter_upwards [ha.average, h t P hP ht hY (|u| + R) _ (half_pos hε)] with k hk hv
  filter_upwards [(tendsto_atTop_add_const_right atTop u ht).eventually hk, hv] with i hi hv'
  rw [hi.2, ← integral_sub hi.1 hg, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_)
    (by simpa using half_lt_self hε)
  filter_upwards [ha.support] with z hz
  have hb (r : ℝ) (hr' : |r| ≤ R) : |u + r| ≤ |u| + R :=
    (abs_add_le _ _).trans (add_le_add le_rfl hr')
  rw [Real.norm_eq_abs]
  simpa only [add_assoc] using
    (hv' (u + x z) (u + y z) (hb _ hz.1) (hb _ hz.2)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
