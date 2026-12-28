module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Ring
import Mathlib.Tactic.Positivity

/-! Subproducts of the calibrated sphere representatives,
including mixtures with the exact magnetic point readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {I : Type} [Fintype I] [DecidableEq I] {S T A : Finset I}
    {r u : I → ℝ} {f q : I → Ω → ℝ} {J : ℕ} {B Δ ℓ σ K L α β d : ℝ}

/-- Original markers in the nominal power-law units, before any
two-point calibration. -/
def nominal (r : I → ℝ) (Δ : ℝ) (f : I → Ω → ℝ) (i : I) := (r i ^ Δ)⁻¹ • f i

/-- Each choice of marker or exact point uses a single joint law for
the retained annuli, with the same per-leg cost. -/
def Mixed (μ : Measure Ω) (S : Finset I) (r : I → ℝ) (Δ : ℝ) (f q : I → Ω → ℝ)
    (B : ℝ) : Prop :=
  ∀ A ⊆ S, Cover μ S (mix A (nominal r Δ f) q) B

/-- Uniform size bound for any subset and any partial replacement
after changing to the actual pair units. -/
theorem Mixed.bound (h : Mixed μ S r Δ f q B) (hB : 0 ≤ B)
    (hw : Width J α β σ ℓ K L) (hd : 1 ≤ 2*d) (hl : 1 ≤ ℓ*d)
    (hg : ∀ i ∈ S, Band J (r i) α β)
    (he : ∀ i ∈ S, Leg μ (f i) (q i) (u i) (r i) ℓ Δ σ K L)
    (hA : A ⊆ S) (hT : T ⊆ S) :
    Second μ (word T (mix A (normalized u f) q)) ((2*d*B)^T.card) := by
  let s (i : I) := if i ∈ A then r i ^ Δ / √(u i) else 1
  apply (h A hA).change hT hB s
  · intro i hi
    have hi' := hT hi
    have hp := (exp_pos _).trans_le (hg i hi').1
    by_cases hm : i ∈ A
    · rw [show s i = r i ^ Δ / √(u i) from ite_eq_left hm,
        abs_of_nonneg (by positivity)]
      exact (he i hi').sphere (hw.relative (hg i hi')) hl
    rw [show s i = 1 from ite_eq_right hm, abs_one]
    exact hd
  intro i hi
  apply EventuallyEq.of_eq
  by_cases hm : i ∈ A
  · have hp := (exp_pos _).trans_le (hg i (hT hi)).1
    have hx : r i ^ Δ ≠ 0 := (Real.rpow_pos_of_pos hp Δ).ne'
    simp only [s, mix, ite_eq_left hm, normalized, nominal, smul_smul]
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hx, one_mul]
  simp only [s, mix, ite_eq_right hm, one_smul]

theorem Mixed.second (h : Mixed μ S r Δ f q B) (hB : 0 ≤ B)
    (hw : Width J α β σ ℓ K L) (hd : 1 ≤ 2*d) (hl : 1 ≤ ℓ*d)
    (hg : ∀ i ∈ S, Band J (r i) α β)
    (he : ∀ i ∈ S, Leg μ (f i) (q i) (u i) (r i) ℓ Δ σ K L)
    (hT : T ⊆ S) :
    Second μ (word T (normalized u f)) ((2*d*B)^T.card) := by
  rw [← show word T (mix T (normalized u f) q) = word T (normalized u f) from
    funext (mixed_full _ _ _)]
  exact h.bound hB hw hd hl hg he hT hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
