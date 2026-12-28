module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Local

/-!
# Vanishing of magnetic readings on compact ranges of scales

The family of tests is indexed by the complexity and the lattice scale.
Testing all comparable scales makes the condition stable under a change of
mesh by any bounded factor. No uniform bound over all factors is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

/-- At fixed complexity and scale there may be arbitrarily many probes. -/
abbrev Tests := ℕ → ℕ → Set Observable

/-- The reading of a local insertion against a test. -/
def pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (X F : Observable) : ℝ :=
  ∫ σ, X σ * F σ ∂ν.toMeasure

theorem pairing_smul (ν : ProbabilityMeasure (SpinConfiguration 2))
    (X F : Observable) (a : ℝ) :
    pairing ν (a • X) F = a * pairing ν X F := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Control the first `m` test families over a common compact range of
scale ratios. -/
def Quiet (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests)
    (m n : ℕ) (X : Observable) (d : ℝ) : Prop :=
  ∀ b ≤ m, ∀ k, k ≤ m * n → n ≤ m * k → ∀ F ∈ Q b k, |pairing ν X F| ≤ d

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : Tests}
    {m n k r : ℕ} {X : Observable} {d e : ℝ}

theorem Quiet.mono (h : Quiet ν Q m n X d) (hr : r ≤ m) (he : d ≤ e) :
    Quiet ν Q r n X e :=
  fun b hb l hl hn F hF => (h b (hb.trans hr) l (hl.trans (Nat.mul_le_mul_right _ hr))
    (hn.trans (Nat.mul_le_mul_right _ hr)) F hF).trans he

theorem Quiet.smul (h : Quiet ν Q m n X d) (a : ℝ) :
    Quiet ν Q m n (a • X) (|a| * d) := by
  intro b hb l hl hn F hF
  rw [pairing_smul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h b hb _ hl hn F hF) (abs_nonneg _)

theorem Quiet.rescale (hr : 0 < r) (hk : k ≤ n) (hn : n ≤ r * k)
    (h : Quiet ν Q (r * m) n X d) : Quiet ν Q m k X d := by
  intro b hb l hl hk' F hF
  have hmr := Nat.le_mul_of_pos_left m hr
  exact h b (hb.trans hmr) l (hl.trans (Nat.mul_le_mul hmr hk))
    (hn.trans ((Nat.mul_le_mul_left r hk').trans_eq (mul_assoc ..).symm)) F hF

/-- A local representative has no visible component on any fixed test family. -/
def Local.Invisible {c : Part} {n : ℕ → ℕ} (Z : Local c n)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests) : Prop :=
  ∀ m : ℕ, ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, Quiet ν Q m (n j) (Z.X j) d

theorem Local.Invisible.along {c : Part} {n φ : ℕ → ℕ} {Z : Local c n}
    (h : Z.Invisible ν Q) (hφ : Tendsto φ atTop atTop) :
    (Z.along hφ).Invisible ν Q :=
  fun m d hd => hφ.eventually (h m d hd)

/-- Closure formulated directly using the free prediction at the unit radius. -/
def ClosedAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests)
    (c : Part) (p : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree p →
    Z.Invisible ν Q → Tendsto (fun j => prediction (Z.X j) (n j)) atTop (𝓝 0)

/-- The reflection-quotient conclusion at degree three supplies precisely
the closure used in the choice of a maximizing radius. -/
theorem closedAt_of_mirror {c : Part} {p : ℝ} (hd : Shell.Detects ν)
    (h : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree p →
      Z.Invisible ν Q → Z.Vanishes ν) : ClosedAt ν Q c p :=
  fun n hn Z hZ hi => (h n hn Z hZ hi).prediction_zero hd hn hZ

theorem ClosedAt.mono {c : Part} {p p' : ℝ} (h : ClosedAt ν Q c p) (hp : p' ≤ p) :
    ClosedAt ν Q c p' :=
  fun n hn Z hZ hi => h n hn Z (hZ.mono hp) hi

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
