module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
public import UniqueCFT.Geometry.Wedge.Conjugate
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A reset with nonzero vacuum expectation is used at finitely many sparse scales. The
product of the complements is small on the vacuum, and the identity is this product plus a
finite sum of terms that end with one reset. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operator moved to the scale exp (-t). -/
noncomputable abbrev lowered (l : Flow (Motion E)) (t : ℝ) (A : E →L[ℂ] E) : E →L[ℂ] E := (l (-t)).conjStarAlgEquiv A

/-- The heated matrix elements of an operator at small scales are those of its vacuum
expectation, uniformly on the unit ball. -/
def Fading (Ω : E) (l : Flow (Motion E)) (p : ℝ → E →L[ℂ] E) (A : E →L[ℂ] E) : Prop :=
  ∀ η > (0:ℝ), ∃ T, ∀ t ≥ T, ∀ x y,
    ‖⟪p 1 x, lowered l t A (p 1 y)⟫_ℂ - ⟪Ω, A Ω⟫_ℂ * ⟪p 1 x, p 1 y⟫_ℂ‖ ≤ η * ‖x‖ * ‖y‖

/-- Local operators of unit scale that are stable under products and smaller scales, fade,
and contain a reset. -/
structure Grain (Ω : E) (l : Flow (Motion E)) (p : ℝ → E →L[ℂ] E) (M : ℝ → VonNeumannAlgebra E)
    (B : Set (E →L[ℂ] E)) : Prop where
  unit : ‖Ω‖ = 1
  vacuum : ∀ t, l t Ω = Ω
  dilate : ∀ t r, 0 < r → conjugate (l t) (M r) = M (Real.exp t * r)
  one : 1 ∈ B
  mul : ∀ A ∈ B, ∀ A' ∈ B, A * A' ∈ B
  shrink : ∀ t, 0 ≤ t → ∀ A ∈ B, lowered l t A ∈ B
  fade : ∀ A ∈ B, Fading Ω l p A
  reset : ∃ A ∈ B, star A = A ∧ ‖A‖ ≤ 1 ∧ (∀ x, ‖x - A x‖ ^ 2 ≤ ‖x‖ ^ 2 - (⟪x, A x⟫_ℂ).re) ∧ 0 < (⟪Ω, A Ω⟫_ℂ).re ∧
    ∃ s, 0 < s ∧ ∀ X ∈ M s, ‖X‖ ≤ 1 → A * (star X * X) * A ∈ B

variable {Ω : E} {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E} {M : ℝ → VonNeumannAlgebra E} {B : Set (E →L[ℂ] E)}
    {J : Conjugation E}

theorem Fading.add {A A' : E →L[ℂ] E} (h : Fading Ω l p A) (h' : Fading Ω l p A') : Fading Ω l p (A + A') := by
  intro η hη
  obtain ⟨T, hT⟩ := h (η / 2) (half_pos hη)
  obtain ⟨T', hT'⟩ := h' (η / 2) (half_pos hη)
  refine ⟨max T T', fun t ht x y => ?_⟩
  have h₁ := hT t (le_trans (le_max_left _ _) ht) x y
  have h₂ := hT' t (le_trans (le_max_right _ _) ht) x y
  have he : lowered l t (A + A') (p 1 y) = lowered l t A (p 1 y) + lowered l t A' (p 1 y) := by
    change (l (-t)).conjStarAlgEquiv (A + A') _ = _
    rw [map_add]
    rfl
  rw [he, inner_add_right, add_apply, inner_add_right, add_mul, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

theorem Fading.smul {A : E →L[ℂ] E} (h : Fading Ω l p A) (c : ℂ) : Fading Ω l p (c • A) := by
  intro η hη
  obtain ⟨T, hT⟩ := h (η / (‖c‖ + 1)) (by positivity)
  refine ⟨T, fun t ht x y => ?_⟩
  have he : lowered l t (c • A) (p 1 y) = c • lowered l t A (p 1 y) := by
    change (l (-t)).conjStarAlgEquiv (c • A) _ = _
    rw [map_smul]
    rfl
  rw [he, inner_smul_right, smul_apply, inner_smul_right, mul_assoc, ← mul_sub, norm_mul]
  have h₁ : ‖c‖ * (η / (‖c‖ + 1)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg c]
  calc
    _ ≤ ‖c‖ * (η / (‖c‖ + 1) * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (hT t ht x y) (norm_nonneg c)
    _ = ‖c‖ * (η / (‖c‖ + 1)) * (‖x‖ * ‖y‖) := by ring
    _ ≤ η * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

namespace Grain
variable (G : Grain Ω l p M B)
include G

theorem span_fading {A : E →L[ℂ] E} (hA : A ∈ Submodule.span ℂ B) : Fading Ω l p A := by
  induction hA using Submodule.span_induction with
  | mem A hA => exact G.fade A hA
  | zero => exact fun η hη => ⟨0, fun t _ x y => by
      have he : lowered l t (0 : E →L[ℂ] E) = 0 := map_zero _
      rw [he, zero_apply, zero_apply, inner_zero_right, inner_zero_right, zero_mul, sub_zero, norm_zero]
      positivity⟩
  | add A A' _ _ h h' => exact h.add h'
  | smul c A _ h => exact h.smul c

theorem span_mul {A A' : E →L[ℂ] E} (hA : A ∈ Submodule.span ℂ B) (hA' : A' ∈ Submodule.span ℂ B) :
    A * A' ∈ Submodule.span ℂ B := by
  have h := Submodule.mul_mem_mul hA hA'
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨C, hC, C', hC', rfl⟩
  exact G.mul C hC C' hC'

end Grain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
