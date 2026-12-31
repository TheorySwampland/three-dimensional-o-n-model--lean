module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet.Positive
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Marginal
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Average
import Mathlib.Tactic

/-! Pair positivity on the empty axis survives both a visible nonnegative insertion and conditioning on internal marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet

open LeeYang
open ExternalField (Profile)
open FixedCenter.Large
open Contact (Positive)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {Λ : Finset Site}
variable {K : Type} [Fintype K] {w : Profile N} {J : K → ↥Λ → ℝ}

private theorem pair_of_density {H φ : Pattern N Λ → ℝ} (hH : Continuous H) (hc : Continuous φ)
    (h : ∀ σ : Pattern N Λ, (∀ i, 0 ≤ (σ i).val a) →
      Positive (fun s => Real.exp (H (Sign.flip a s σ)) * φ (Sign.flip a s σ))) (x y : ↥Λ) :
    0 ≤ mean H (fun σ => φ σ * (σ x).val a * (σ y).val a) := by
  refine Contact.mean_nonneg hH ((hc.mul (continuous_bias x a)).mul (continuous_bias y a))
    a fun σ hσ => ?_
  have hp := ((h σ hσ).mul (axial_positive hσ x)).mul (axial_positive hσ y)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hp

variable {φ : Pattern N Λ → ℝ}

/-- A nonnegative insertion depending on the other coordinates and on the
absolute values of the empty-axis coordinates. -/
theorem mean_nonneg (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k x, 0 ≤ J k x)
    (hc : Continuous φ) (hp : ∀ σ, 0 ≤ φ σ)
    (hi : ∀ (s : ↥Λ → ℤˣ) σ, φ (Sign.flip a s σ) = φ σ) (x y : ↥Λ) :
    0 ≤ mean (Wire.action β a Λ w J) (fun σ => φ σ * (σ x).val a * (σ y).val a) := by
  refine pair_of_density (Auxiliary.wire_continuous β a Λ w J) hc ?_ x y
  intro σ hσ
  simp only [hi]
  exact (density_positive hβ hw hJ hσ).mul (Positive.const (hp σ))

/-- The same insertion with a prescribed set of open bonds. The weight
already includes the closing probabilities of all remaining bonds. -/
theorem marked_mean_nonneg (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k x, 0 ≤ J k x)
    (hc : Continuous φ) (hp : ∀ σ, 0 ≤ φ σ)
    (hi : ∀ (s : ↥Λ → ℤˣ) σ, φ (Sign.flip a s σ) = φ σ) (A : Finset Flag.Bond) (x y : ↥Λ) :
    0 ≤ mean (Wire.action β a Λ w J) (fun σ =>
      φ σ * Flag.weight β (Flag.bonds Λ) (Flag.axis a σ) A * (σ x).val a * (σ y).val a) := by
  refine pair_of_density (Auxiliary.wire_continuous β a Λ w J)
    (hc.fun_mul (Flag.continuous_weight β a Λ A)) ?_ x y
  intro σ hσ
  simp only [hi, mul_left_comm _ (φ σ)]
  exact (Positive.const (hp σ)).mul (marked_positive hβ hw hJ hσ A)

theorem flag_nonneg (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k x, 0 ≤ J k x)
    (A : Finset Flag.Bond) (x y : ↥Λ) :
    0 ≤ mean (Wire.action β a Λ w J) (fun σ =>
      Flag.weight β (Flag.bonds Λ) (Flag.axis a σ) A * (σ x).val a * (σ y).val a) := by
  simpa only [one_mul] using marked_mean_nonneg hβ hw hJ (φ := fun _ => 1)
    continuous_const (fun _ => zero_le_one) (fun _ _ => rfl) A x y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet
end
