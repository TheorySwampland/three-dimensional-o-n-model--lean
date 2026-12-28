module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Choice
public import Mathlib.Analysis.Normed.Operator.Basic

/-! The whole-lattice part of Ir8 (10). One radial vector and one
dilation operator work at every magnification of a given endpoint.
The exterior functional can depend on the selected wall signs. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical.Interaction Filter
open scoped Topology

/-- A centered magnetic insertion, in the sector with spectral
lower endpoint at least `e`. -/
structure Ball (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (e D : ℝ) where
  step : V →L[ℝ] V
  vector : V
  contract : ‖step‖ ≤ (2:ℝ)^(-e)
  size : ‖vector‖ ≤ D

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e D : ℝ}

theorem Ball.bound (B : Ball V e D) (j : ℕ) :
    ‖(B.step ^ j) B.vector‖ ≤ ((2:ℝ)^j)^(-e) * D := by
  induction j with
  | zero => simpa only [pow_zero, Real.one_rpow, one_mul] using! B.size
  | succ j ih =>
    rw [pow_succ', pow_succ' (2:ℝ), Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    exact B.step.le_of_opNorm_le_of_le B.contract ih

theorem Ball.read (B : Ball V e D) {j : ℕ} {F : V →L[ℝ] ℝ} (hF : ‖F‖ ≤ 1)
    {w : ℕ → ℝ} (h : Tendsto w atTop (𝓝 (F ((B.step ^ j) B.vector)))) :
    limsup w atTop ≤ D * ((2:ℝ)^j)^(-e) := by
  rw [h.limsup_eq, mul_comm D]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (F.le_of_opNorm_le_of_le hF (B.bound j)).trans_eq (one_mul _)

/-- The free versus whole-lattice comparison Ir8 (5) on fine
diagonals and magnetic recovery for the outer sign. No continuum wall
upper bound is part of these data. -/
def ComparisonAtScale (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ)
    (E : FieldLaw 2 → ℝ) (H : Dipole) : Prop :=
  ∃ C > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∃ n : ℕ, ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ →
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (B : Ball V (E Q) D),
      ∀ S : ℕ → ℝ, Tendsto S atTop atTop → HasFieldLimit atTop (zoom P G ∘ S) Q →
      ∀ j b : ℕ, n ≤ b → ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ a in atTop, good i a) ∧
        ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Tendsto v atTop atTop →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            limsup (front (L ∘ v) G H S (j+b) ∘ φ) atTop ≤
              C * limsup (whole (L ∘ v) G H S j ∘ φ) atTop +
              C * ((2:ℝ)^b)^(-(4*Δ)) * limsup (front (L ∘ v) G H S j ∘ φ) atTop ∧
            ∃ F : V →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧
              Tendsto (whole (L ∘ v) G H S j ∘ φ) atTop (𝓝 (F ((B.step ^ j) B.vector)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
