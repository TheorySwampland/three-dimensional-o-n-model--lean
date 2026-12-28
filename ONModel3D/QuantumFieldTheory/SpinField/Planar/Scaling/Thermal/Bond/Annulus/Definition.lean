module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection

/-! Approximate a sphere using two bounded annular magnetic tests.
Only pairings at equal approximation index enter the continuum data.
There is no assumed Cauchy property, limiting random variable, or
power law for the radial profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

/-- The inner radius can be chosen anew at each accuracy. -/
structure Annulus where
  outer : ℝ → ℕ → Test
  inner : ℝ → ℕ → Test
  support : ∀ a : ℝ, 0 < a → ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
    Annular a (outer a m) ∧ ∃ b : ℝ, 0 < b ∧ 4*b < a ∧ b < δ*a ∧ Annular b (inner a m)

namespace Annulus

variable {S : LatticeFamily} {Q : FieldLaw 2} {A : Annulus}
    {J : ℝ → ℝ} {u : ℕ → ℕ}

/-- Only scalar integrals of the limiting magnetic law. -/
structure Profile (A : Annulus) (Q : FieldLaw 2) (J : ℝ → ℝ) : Prop where
  one : J 1 = 1
  positive : ∀ b : ℝ, 0 < b → 0 < J b
  nested : ∀ a b : ℝ, 0 < a → 0 < b →
    Tendsto (fun m => ⟪probe Q (A.outer a m),probe Q (A.outer b m)⟫_ℝ) atTop (𝓝 (J (b/a)))
  reflection : Tendsto (fun m =>
    ⟪probe Q (A.outer 1 m),probe Q (across (A.outer 1 m))⟫_ℝ) atTop (𝓝 (J 4 ^ 2))
  mixed : ∀ a : ℝ, 0 < a →
    Tendsto (fun m => ⟪probe Q (A.inner a m),probe Q (A.outer a m)⟫_ℝ) atTop (𝓝 1)

/-- One exterior magnetic dipole orients the unit annulus. -/
def Positive (A : Annulus) {Q : FieldLaw 2} (hQ : Collision.HasProducts Q) : Prop :=
  ∃ H : Infrared.Dipole, H.Admissible ∧ H.Outside ∧
    ∃ c > (0 : ℝ), ∀ᶠ m in atTop, c < ⟪probe Q (A.outer 1 m),dipole H hQ⟫_ℝ

/-- First fix a pair of bounded tests, then pass to sufficiently fine
lattices. All entries of the Gram inequality are scalar resamplings. -/
def Transfer (A : Annulus) (ν : State) (hS : IsRawField S) (f : RealTest)
    (hup : ∀ i, 0 < u i) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
    Gram ν a (u i) (sample ν hS f (reciprocal (u i) (hup i)) (A.inner a m))
      (Real.sqrt (1+δ)) δ

/-- The same two-leg comparison as for the limiting scalar, expressed
entirely in terms of scalar integrals. -/
def Measures (J : ℝ → ℝ) (μ : Crossing.Spectrum) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c * J r⁻¹ ≤ (∫ x, r ^ x.1 ∂μ .singlet) ∧ (∫ x, r ^ x.1 ∂μ .singlet) ≤ C * J r⁻¹

theorem Profile.norm_sq (h : Profile A Q J) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => ‖probe Q (A.outer a m)‖ ^ 2) atTop (𝓝 1) := by
  simpa only [real_inner_self_eq_norm_sq,div_self ha.ne',h.one] using h.nested a a ha ha

theorem Profile.norm (h : Profile A Q J) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => ‖probe Q (A.outer a m)‖) atTop (𝓝 1) := by
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] using (h.norm_sq ha).sqrt

end Annulus
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
