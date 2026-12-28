module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Window

/-! Joint records across the moving layers. The local-history comparison
and the fixed-degree moment estimates are used in their own laws, before
any observation or randomized postprocessing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open WordJet WordJet.Thread PowerSeries
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → History}
    {z : ∀ s, Thread.Path (F s)} {k B : ℕ}

/-- Comparison of real histories, local formal rows and the initial
coefficient on each side. The upper bounds involve no stationary jets
when the second series is taken to be the constant one. -/
structure Expansion (l : Filter ι) (a : ι → ℝ) (F : ι → History)
    (z : ∀ s, Thread.Path (F s)) (k B : ℕ) : Prop extends LocalSize l a F z k B where
  real : ∀ R : ℕ, ∀ᶠ s in l,
    (F s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ R) (a s ^ R) (√(a s))
  rows : ∀ J : ℕ, ∀ᶠ m in atTop, ∀ᶠ s in l, (z s).Estimates k m J (a s)
  mass : ∀ᶠ s in l, ∑ x ∈ (F s).law.atoms, (F s).law.q x ≤ 1
  stationary : ∀ᶠ s in l, ∀ x ∈ (F s).law.atoms,
    coeff 0 ((z s).second x (F s).length) = 1

/-- The complete stationary path and the common truncated moving expansion
differ by an arbitrary power. All cutoffs are fixed before looking at s. -/
theorem Expansion.full (h : Expansion l a F z k B) (ha : PositiveScale l a) (R : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, variation (F s).law.atoms (F s).law.p
      (fun x => (F s).law.q x * evaluation (z s) m x) ≤ a s ^ R := by
  filter_upwards [Thread.Path.relative_along ha h.length h.real h.rows (2*(R+2))]
    with m hr
  filter_upwards [ha.pos, ha.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4),
    hr, h.stationary, h.mass, h.toLocalSize.evaluation ha m] with s hp hu he hs hm ht
  exact path_variation hp hu he hs hm ht

variable {T : ι → Pair} {W : ℕ → ∀ s, (T s).Ω → ℝ}

theorem Expansion.observe (h : Expansion l a F z k B) (ha : PositiveScale l a)
    (ho : ∀ m, ∀ᶠ s in l, Observation (F s).law (T s) (evaluation (z s) m) (W m s))
    (R : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, variation (T s).atoms (T s).p
      (fun x => (T s).q x * W m s x) ≤ a s ^ R := by
  filter_upwards [h.full ha R] with m hm
  filter_upwards [ho m, hm] with s hs ht
  exact hs.contract.trans ht

/-- After a common observation, restore relative accuracy on an event
with high probability in *both* laws. The additional moments are taken
only on the actual side at each fixed positive degree. -/
theorem Expansion.relative (h : Expansion l a F z k B) (ha : PositiveScale l a)
    (ho : ∀ m, ∀ᶠ s in l, Observation (F s).law (T s) (evaluation (z s) m) (W m s))
    (hc : ∀ᶠ s in l, ∀ x ∈ (F s).law.atoms, coefficient (z s) 0 x = 1)
    (hp : ∀ i d : ℕ, ∀ᶠ s in l, ∑ x ∈ (F s).law.atoms, (F s).law.q x *
      |coefficient (z s) (i+1) x / a s| ^ d ≤ (√(a s))⁻¹) (R : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, ∃ g ⊆ (T s).atoms,
      (∑ x ∈ (T s).atoms \ g, ((T s).p x + (T s).q x) ≤ a s ^ R) ∧
      ∀ x ∈ g, 0 < (T s).q x ∧ |(T s).p x / (T s).q x - W m s x| ≤ a s ^ R ∧
        |(T s).p x / (T s).q x - 1| ≤ √(a s) := by
  filter_upwards [h.observe ha ho (2*R+3)] with m hm
  filter_upwards [ha.pos, ha.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/16),
      ho m, hm, positive_moment ha hc (fun i => hp i _)
        (by omega : 0 < 4 * (2*R+4)) m] with s hs hu hobs he hmoment
  exact pointwise (T s) (W m s) hs hu R he ((hobs.moment _ _).trans hmoment)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
