module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint

/-! Align the normalized real and complex endpoint words with the
finite angular comparison. The factor of sixteen is produced by the
four contractions in the complex basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Colour (Leg Placement)
open Ring.Endpoint (spin phase_spin)

variable {Λ : Finset Site} {t : ℝ} {n : ℕ}

def normFactor (t : ℝ) (n : ℕ) : ℝ := unit t n ^ 4 * unit 1 n ^ 4

theorem normFactor_nonneg (t : ℝ) (n : ℕ) : 0 ≤ normFactor t n := by
  unfold normFactor
  positivity

def ordinary (p : Placement t n) (q : Placement 1 n) (σ : SpinConfiguration 2) :=
  ∏ i, (σ (p i)).val i.1 * (σ (q i)).val i.1

def charged (p : Placement t n) (q : Placement 1 n) (σ : SpinConfiguration 2) :=
  (∏ i, (2 : ℂ)⁻¹ * (phase (σ (p i)) * conj (phase (σ (q i))))).re

theorem continuous_ordinary (p : Placement t n) (q : Placement 1 n) :
    Continuous (ordinary p q) := by unfold ordinary; fun_prop

theorem continuous_charged (p : Placement t n) (q : Placement 1 n) :
    Continuous (charged p q) := by unfold charged phase; fun_prop

theorem spin_coord (z : Config ↥Λ) {x : Site} (hx : x ∈ Λ) (i : Fin 2) :
    (spin Λ z x).val i = coord i (z ⟨x,hx⟩) := by
  rw [← coord_point, show XY.point (spin Λ z x) = z ⟨x,hx⟩ from
    Circle.ext ((IntegerCharge.Growth.phase_eq _).symm.trans (phase_spin z hx))]

theorem ordinary_eq (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ)
    (p : Placement t n) (q : Placement 1 n) (z : Config ↥Λ) :
    ordinary p q (spin Λ z) = realWord Prod.fst (positions hi p) (positions ho q) z := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [spin_coord z (hi (p i).property), spin_coord z (ho (q i).property)]
  rfl

theorem charged_eq (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ)
    (p : Placement t n) (q : Placement 1 n) (z : Config ↥Λ) :
    charged p q (spin Λ z) = (source true Prod.fst (positions hi p) (positions ho q) z).re := by
  unfold charged source
  rw [ContinuousMap.prod_apply]
  refine congrArg Complex.re <| Finset.prod_congr rfl fun i _ => ?_
  rw [phase_spin z (hi (p i).property), phase_spin z (ho (q i).property),
    pair_apply, ite_eq_left (show true = true from rfl), form_plus, show dual true 0 = 1 from rfl, form_minus]
  simp [weight, size, positions]

theorem ordinary_scale (p : Placement t n) (q : Placement 1 n) (σ : SpinConfiguration 2)
    (h : ∀ i : Leg, 0 ≤ (σ (p i)).val i.1 * (σ (q i)).val i.1) :
    Colour.amplitude p σ * Colour.amplitude q σ = ordinary p q σ / normFactor t n := by
  have hc : Fintype.card Leg = 4 := by simp [Leg]
  unfold Colour.amplitude Colour.leg normFactor ordinary
  rw [← Finset.prod_mul_distrib]
  simp_rw [div_mul_div_comm, ← abs_mul, abs_of_nonneg (h _)]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hc, mul_pow]

theorem charged_scale (p : Placement t n) (q : Placement 1 n) (σ : SpinConfiguration 2) :
    (Colour.word p σ * conj (Colour.word q σ)).re / 16 = charged p q σ / normFactor t n := by
  have hc : Fintype.card Leg = 4 := by simp [Leg]
  let z := (∏ i, phase (σ (p i))) * conj (∏ i, phase (σ (q i)))
  have h₁ : Colour.word p σ * conj (Colour.word q σ) = z / (normFactor t n : ℂ) := by
    simp only [Colour.word, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hc,
      map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm, normFactor,
      Complex.ofReal_mul, Complex.ofReal_pow, z]
  have h₂ : charged p q σ = ((1 / 16 : ℝ) : ℂ).re * z.re := by
    unfold charged
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
      Finset.prod_mul_distrib, ← map_prod]
    change (((2 : ℂ)⁻¹ ^ 4) * z).re = _
    norm_num [Complex.mul_re]
  rw [h₁, h₂, div_eq_mul_inv z, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
