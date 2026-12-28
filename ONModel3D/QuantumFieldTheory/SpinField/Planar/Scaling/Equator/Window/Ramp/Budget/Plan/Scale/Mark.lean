module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Saving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Almost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the completed magnetic table on a moving shell. The additive
error, unlike the main term, is independent of the initial information. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale Filter
open Trial.Magnetic (Tag)
open scoped ENNReal

theorem eventually_mark {α : ℝ} (ha : 0 < α) (C B : ℝ) (J : ℕ) :
    ∀ᶠ N : ℝ in atTop, 343 ≤ N ∧ 343*B ≤ N^((1:ℝ)/2) ∧
      4 * B * magneticConstant α C J ≤ N^(epsilon α/4) := by
  filter_upwards [eventually_ge_atTop 343,
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/2)).eventually_ge_atTop (343*B),
    eventually_magnetic ha C B J] with N hn hb hc
  exact ⟨hn,hb,hc⟩

namespace MagneticPrice

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site} {B m J C κ : ℝ}

include p

theorem shell_error (hu : U ⊆ move c (box (2*R))) (hm : 1 ≤ m) (hN : m ≤ N)
    (he : E ≤ B / N^4) (hb : 343*B ≤ N^((1:ℝ)/2)) :
    ((t.B U).card:ℝ) * E ≤ 1/m^2 := by
  have hn := t.size.base
  have hm₀ := zero_lt_one.trans_le hm
  refine (mul_le_mul (t.size.candidates hu) he p.error (by positivity)).trans ?_
  rw [← mul_div_assoc,show 343 * N^t.δ * B = 343 * B * N^t.δ by ring]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
    (by positivity)).trans ?_
  rw [← Real.rpow_add hn]
  have h : N^((1:ℝ)/2+t.δ) ≤ N^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [t.size.upper])
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [show N^2 / N^4 = 1/N^2 by field_simp]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm₀.le hN 2)

omit p in
theorem shell_main (hm : 1 ≤ m) (hN : m ≤ N) (hj : 0 ≤ J)
    (hB : 0 ≤ B) (ha : A ≤ B * J) (hk : 8*κ ≤ epsilon t.α)
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4)) :
    512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) ≤
      (m^κ)⁻¹ / 2 * J := by
  have hn := t.size.base
  have hm₀ := zero_lt_one.trans_le hm
  have hC := t.resolution.growth.constant_pos
  have hs := epsilon_pos t.stop.pos
  have h₁ : 2 * (512000 * B * ((1 + 18/epsilon t.α) * t.J * t.C)) ≤ N^(epsilon t.α/4) := by
    refine le_trans ?_ hr
    unfold magneticConstant
    linarith only [hB,show 0 ≤ B * (1 + 18/epsilon t.α) * t.J * t.C by positivity]
  have h₂ : m^κ ≤ N^(epsilon t.α/4) :=
    (Real.rpow_le_rpow_of_exponent_le hm (by linarith only [hk,hs])).trans
      (Real.rpow_le_rpow hm₀.le hN (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (by norm_num : 0 ≤ (512000:ℝ))) (by positivity)).trans ?_
  rw [show 512000 * (B * J) * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) =
      512000 * B * ((1 + 18/epsilon t.α) * t.J * t.C) * N^(-epsilon t.α/2) * J by ring]
  refine mul_le_mul_of_nonneg_right ?_ hj
  rw [le_div_iff₀' (by norm_num),← mul_assoc,← one_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hn,← Real.rpow_add hn,show epsilon t.α/4 + -epsilon t.α/2 +
      epsilon t.α/4 = 0 by ring,Real.rpow_zero]

theorem shell_height (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hm : 1 ≤ m) (hN : m ≤ N) (hj : 0 ≤ J) (hF : F ∅ = 0)
    (hB : 0 ≤ B) (he : E ≤ B / N^4) (ha : A ≤ B * J) (hc : 1 ≤ C)
    (hk : 8*κ ≤ epsilon t.α) (hb : 343*B ≤ N^((1:ℝ)/2))
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X → Finset Tag → ℝ≥0∞) (hG : ∀ L, Inside V L → AEMeasurable (fun x => G x L) μ)
    (hp : ∀ L, Inside V L → 0 ≤ F L)
    (hg : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≤ ENNReal.ofReal (F L)) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal ((m^κ)⁻¹ / 2) * ENNReal.ofReal J + ENNReal.ofReal (C / m^2) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hc₀ := zero_lt_one.trans_le hc
  refine (p.completed_ae hu hn μ G hG hp hg).trans ?_
  rw [hF,zero_add,add_comm,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add (shell_main (t := t) hm hN hj hB ha hk hr)
    ((p.shell_error hu hm hN he hb).trans (div_le_div_of_nonneg_right hc (sq_nonneg _))))

omit p in
theorem shell_integrated {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {G : X → Finset Tag → ℝ≥0∞} {Z : ℝ≥0∞}
    (p' : t.MagneticPrice U V (fun L => (∫⁻ x, G x L ∂μ).toReal) E A)
    (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hm : 1 ≤ m) (hN : m ≤ N)
    (hF : (∫⁻ x, G x ∅ ∂μ) = 0)
    (hB : 0 ≤ B) (he : E ≤ B / N^4) (ha : A ≤ B * Z.toReal) (hc : 1 ≤ C)
    (hk : 8*κ ≤ epsilon t.α) (hb : 343*B ≤ N^((1:ℝ)/2))
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (hG : ∀ L, Inside V L → AEMeasurable (fun x => G x L) μ)
    (hf : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≠ ∞) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal ((m^κ)⁻¹ / 2) * Z + ENNReal.ofReal (C / m^2) :=
  (p'.shell_height hu hn hm hN ENNReal.toReal_nonneg (by rw [hF,ENNReal.toReal_zero])
    hB he ha hc hk hb hr μ G hG (fun _ _ => ENNReal.toReal_nonneg)
    (fun L hL => (ENNReal.ofReal_toReal (hf L hL)).symm.le)).trans
      (add_le_add (mul_le_mul_right ENNReal.ofReal_toReal_le _) le_rfl)

end MagneticPrice

theorem shell_extra {N C m : ℝ} {Y H : ℝ≥0∞}
    (hm : 1 ≤ m) (hN : m ≤ N) (hc : 2 ≤ C) (hy : Y ≤ H + ENNReal.ofReal (1/m^2)) :
    Y + ENNReal.ofReal (1/N^4) ≤ H + ENNReal.ofReal (C/m^2) := by
  have hm₀ := zero_lt_one.trans_le hm
  refine (add_le_add hy le_rfl).trans ?_
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  have h : m^2 ≤ N^4 := (pow_le_pow_left₀ hm₀.le hN 2).trans
    (pow_le_pow_right₀ (hm.trans hN) (by norm_num))
  refine (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) h)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num; exact hc) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
