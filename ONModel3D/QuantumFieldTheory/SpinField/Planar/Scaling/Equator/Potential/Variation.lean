module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Extraction

/-! Quantitative consequences of the variation of one physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- A symmetric integer time window. It contains both coordinate legs
starting at the center for every pair of labels with this bound. -/
def band (a : ℕ) := Icc (-(a : ℝ)) (a : ℝ)

def mass (a : ℕ) (f : ℝ → ℝ) := ∫ s in band a, |f s|

variable {a : ℕ} {f g : ℝ → ℝ} {x : ℝ}

theorem segment_le (hx : |x| ≤ a) (hg : IntegrableOn g (band a))
    (h : ∀ s ∈ band a, |f s| ≤ |g s|) :
    |∫ s in (0 : ℝ)..x, f s| ≤ mass a g := by
  have hsub : uIoc 0 x ⊆ band a := by
    have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
    exact uIoc_subset_uIcc.trans (Icc_subset_Icc (le_min (neg_nonpos.mpr ha) (abs_le.mp hx).1)
      (max_le ha (abs_le.mp hx).2))
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, ← Real.norm_eq_abs]
  have hi : IntegrableOn (fun s => |g s|) (band a) := hg.abs
  refine (norm_integral_le_of_norm_le (hi.mono_set hsub) ?_).trans
    (setIntegral_mono_set hi (.of_forall fun s => abs_nonneg _) hsub.eventuallySubset)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Real.norm_eq_abs]
  exact h s (hsub hs)

/-- Single-radius variation of the unsmoothed two-shoulder table.
The other radius is held fixed, and the second formula follows from
the symmetry of the table. -/
structure Variation (V : ℕ → ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (W : ℕ → ℝ → ℝ → ℝ) : Prop where
  symm : ∀ k x y, V k x y = V k y x
  integrable : ∀ k t a b, IntervalIntegrable (fun u => G k (t + u)) volume a b
  change : ∀ k t x y, V k (t + x) (t + y) = V k t (t + y) +
    Real.pi / 2 * (∫ u in (0 : ℝ)..x, G k (t + u)) +
    Real.pi * (∫ u in (0 : ℝ)..x, W k (t + u) (t + y))

/-- Each time window has one integrated majorant for all the other
radius labels. No uniformity across arbitrarily fine angles is required
from any single mesh. -/
structure Expense (W : ℕ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) where
  cover : ℕ → ℕ → ℕ → ℝ → ℝ
  integrable : ∀ a k i, IntegrableOn (cover a k i) (band a)
  dominates : ∀ a k i, ∀ s ∈ band a, ∀ y : ℝ, |y| ≤ a →
    |W k (t i + s) (t i + y)| ≤ |cover a k i s|
  finite : ∀ a, ∃ C : ℝ, ∀ n : ℕ, ∀ᶠ i in atTop,
    ∑ k ∈ Finset.range n, mass a (cover a k i) ≤ C

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ} {t : ℕ → ℝ}

def Expense.cost (h : Expense W t) (a k i : ℕ) := mass a (h.cover a k i)

theorem Expense.work (h : Expense W t) : Work h.cost :=
  ⟨fun _ _ _ => integral_nonneg fun _ => abs_nonneg _, h.finite⟩

/-- The radial comparison is in local L¹. Pointwise convergence is
not required, even along the selected realization. -/
def Radial (G : ℕ → ℝ → ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a, Tendsto (fun z : ℕ × ℕ => mass a (fun s => G z.1 (t z.2 + s) - f s))
    angles (𝓝 0)

theorem Variation.radial_error (h : Variation V G W)
    (hf : ∀ u v, IntervalIntegrable f volume u v) {x : ℝ} (hx : |x| ≤ a)
    (k : ℕ) (u : ℝ) :
    |(∫ s in (0 : ℝ)..x, G k (u + s)) - ∫ s in (0 : ℝ)..x, f s| ≤
      mass a (fun s => G k (u + s) - f s) := by
  rw [← intervalIntegral.integral_sub (h.integrable k u 0 x) (hf 0 x)]
  apply segment_le hx _ (fun _ _ => le_rfl)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    (neg_nonpos.mpr (Nat.cast_nonneg a) |>.trans (Nat.cast_nonneg a))).mp
  exact (h.integrable k u _ _).sub (hf _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
