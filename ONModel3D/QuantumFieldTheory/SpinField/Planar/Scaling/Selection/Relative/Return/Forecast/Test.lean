module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! A common bound for all pairs of continuous spin tests in two
opposite half boxes. Both tests may also read the finite true layer
outside the same hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Finset MeasureTheory StatisticalMechanics
open Recovery.Cell (information)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : Site}
    {m h B s : ℕ} {a b : ℝ}

def controls (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : Site) (h m B s : ℕ) (a : ℝ) : Prop :=
  let J := record p h (box m)
  ∀ P Q : Finset Site, P ⊆ box (B*s) → Q ⊆ box (B*s) →
    (∀ x ∈ P, 400*(s:ℤ) ≤ x 0) → (∀ y ∈ Q, y 0 ≤ -400*(s:ℤ)) →
    ∀ f g : SpinConfiguration 2 → ℝ,
      Continuous f → Continuous g →
      DependsOn f ((J ∪ P : Finset Site) : Set Site) →
      DependsOn g ((J ∪ Q : Finset Site) : Set Site) →
      (∀ σ, |f σ| ≤ 1) → (∀ σ, |g σ| ≤ 1) →
      (∫ σ, f σ * g σ ∂ν.toMeasure) -
        (∫ σ, ν.toMeasure[f | information (J : Set Site)] σ *
          ν.toMeasure[g | information (J : Set Site)] σ ∂ν.toMeasure) ≤ a

theorem controls.mono (h₁ : controls ν p h m B s a) (h₂ : a ≤ b) :
    controls ν p h m B s b := by
  intro P Q hp hq hx hy f g hf hg hl hr hF hG
  exact (h₁ P Q hp hq hx hy f g hf hg hl hr hF hG).trans h₂

theorem controls.two (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : Site) (h m B s : ℕ) :
    controls ν p h m B s 2 := by
  intro P Q _ _ _ _ f g _ _ _ _ hF hG
  let J := record p h (box m)
  have hc (v : SpinConfiguration 2 → ℝ) (hv : ∀ σ, |v σ| ≤ 1) :
      ∀ᵐ σ ∂ν.toMeasure, |ν.toMeasure[v | information (J : Set Site)] σ| ≤ 1 := by
    exact ae_bdd_abs_condExp_of_ae_bdd_abs (μ := ν.toMeasure)
      (m := information (J : Set Site)) (R := 1) (f := v)
      (.of_forall hv)
  have hb {u v : SpinConfiguration 2 → ℝ}
      (hu : ∀ᵐ σ ∂ν.toMeasure, |u σ| ≤ 1) (hv : ∀ᵐ σ ∂ν.toMeasure, |v σ| ≤ 1) :
      |∫ σ, u σ * v σ ∂ν.toMeasure| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq
      (by rw [probReal_univ,mul_one])
    filter_upwards [hu,hv] with σ h₁ h₂
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
  rw [show (2:ℝ) = 1+1 by norm_num,sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (hb (.of_forall hF) (.of_forall hG)))
    ((neg_le_abs _).trans (hb (hc f hF) (hc g hG)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
