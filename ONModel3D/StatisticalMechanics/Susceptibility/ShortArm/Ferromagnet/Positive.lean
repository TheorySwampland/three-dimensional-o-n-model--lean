module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet.Orbit
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Bond
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Draw
import Mathlib.Tactic

/-! On each sign orbit the joint Boltzmann weight of a spin and an arbitrary internal mark pattern has nonnegative Fourier coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet

open LeeYang
open MeasureTheory
open ExternalField (Profile)
open ExternalField.Decay (Internal tail head)
open FixedCenter.Large
open FixedCenter.Large.Sign (flip_hidden)
open Contact (Positive)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {Λ : Finset Site}
variable {K : Type} [Fintype K] {w : Profile N} {J : K → ↥Λ → ℝ}

variable {σ : Pattern N Λ}

theorem axial_positive (hσ : ∀ i, 0 ≤ (σ i).val a) (i : ↥Λ) :
    Positive (fun s => (Sign.flip a s σ i).val a) := by
  simp only [flip_hidden]
  exact (Positive.single i).mul (Positive.const (hσ i))

theorem outside_positive (hJ : ∀ k i, 0 ≤ J k i) (hσ : ∀ i, 0 ≤ (σ i).val a) :
    Positive (fun s => ∏ k, Real.cosh (projection (J k) a (Sign.flip a s σ))) := by
  refine Positive.prod _ fun k _ => Positive.cosh ?_
  unfold projection
  refine Positive.sum _ fun i _ => ?_
  exact (Positive.const (hJ k i)).mul (axial_positive hσ i)

theorem inside_positive (hβ : 0 ≤ β) (hσ : ∀ i, 0 ≤ (σ i).val a) (A : Finset Flag.Bond) :
    Positive (fun s =>
      (∏ e : Internal Λ, Real.exp (axialBond β a (Sign.flip a s σ) e)) *
        Flag.weight β (Flag.bonds Λ) (Flag.axis a (Sign.flip a s σ)) A) := by
  simp only [mark_product, ← Finset.prod_mul_distrib]
  refine Positive.prod _ fun e _ => ?_
  simp only [axialBond, flip_hidden]
  exact Positive.bond hβ (hσ (tail e)) (hσ (head e)) (tail e) (head e) (e.val ∈ A)

theorem marked_positive (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k i, 0 ≤ J k i)
    (hσ : ∀ i, 0 ≤ (σ i).val a) (A : Finset Flag.Bond) :
    Positive (fun s => Real.exp (Wire.action β a Λ w J (Sign.flip a s σ)) *
      Flag.weight β (Flag.bonds Λ) (Flag.axis a (Sign.flip a s σ)) A) := by
  obtain ⟨c,hc,he⟩ := split β hw J σ
  simp only [he, mul_assoc]
  exact (Positive.const hc.le).mul ((outside_positive hJ hσ).mul (inside_positive hβ hσ A))

theorem density_positive (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k i, 0 ≤ J k i)
    (hσ : ∀ i, 0 ≤ (σ i).val a) :
    Positive (fun s => Real.exp (Wire.action β a Λ w J (Sign.flip a s σ))) := by
  have h := Positive.sum (Flag.bonds Λ).powerset
    (fun A _ => marked_positive hβ hw hJ hσ A)
  simpa only [← Finset.mul_sum, Flag.weight_sum, mul_one] using h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet
end
