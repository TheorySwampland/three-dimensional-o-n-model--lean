module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two nonnegative top eigenvectors that cannot be split and are not orthogonal agree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut)
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "L" => Lp ℂ 2 μ

/-- A nonnegative vector plus a nonnegative vector of the same length forces zero. -/
private theorem zero_of_length {f a : L} (hf : f ∈ positive μ) (ha : a ∈ positive μ) (h : ‖f + a‖ = ‖f‖) : a = 0 := by
  have h₁ := norm_add_sq (𝕜 := ℂ) f a
  have h₂ : 0 ≤ RCLike.re ⟪f, a⟫_ℂ := (inner_positive hf ha).1
  rw [h] at h₁
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

private theorem halves_orthogonal {a w : L} (h : ‖a‖ = ‖w‖) : (⟪a + w, a - w⟫_ℂ).re = 0 := by
  have h₁ : (⟪w, a⟫_ℂ).re = (⟪a, w⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  rw [inner_add_left, inner_sub_right, inner_sub_right, Complex.add_re, Complex.sub_re, Complex.sub_re, h₁,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h]
  ring

theorem top_unique [IsFiniteMeasure μ] {K : L →L[ℂ] L} (hk : Keeps K) (hs : K.adjoint = K) {f g : L} {c : ℝ}
    (hc : 0 ≤ c) (hf : f ∈ positive μ) (hg : g ∈ positive μ) (hn : ‖f‖ = ‖g‖) (ef : K f = (c : ℂ) • f)
    (eg : K g = (c : ℂ) • g) {t : Set X} {ht : MeasurableSet t} (tf : cut μ t ht f = f) (tg : cut μ t ht g = g)
    (hb : ∀ x, ‖K (cut μ t ht x)‖ ≤ c * ‖cut μ t ht x‖)
    (af : ∀ s hs, Commute (cut μ s hs) K → cut μ s hs f = f ∨ cut μ s hs f = 0)
    (ag : ∀ s hs, Commute (cut μ s hs) K → cut μ s hs g = g ∨ cut μ s hs g = 0)
    (hp : 0 < (⟪f, g⟫_ℂ).re) : f = g := by
  let w := f - g
  have hw : ∀ᵐ z ∂μ, (w z).im = 0 := by
    filter_upwards [hf, hg, Lp.coeFn_sub f g] with z h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, Complex.sub_im, h₁.2, h₂.2, sub_zero]
  obtain ⟨s, ms, ha, hy, hy'⟩ := abs_exists hw
  set a := sign s ms w
  have hna : ‖a‖ = ‖w‖ := sign_norm s ms w
  have hwt : cut μ t ht w = w := by rw [map_sub, tf, tg]
  have hat : cut μ t ht a = a := by
    have h₁ : Commute (sign s ms) (cut μ t ht) :=
      (cut_commute s t ms ht).sub_left (cut_commute sᶜ t ms.compl ht)
    have h₂ : sign s ms (cut μ t ht w) = cut μ t ht (sign s ms w) := DFunLike.congr_fun h₁.eq w
    rw [hwt] at h₂
    exact h₂.symm
  have ew : K w = (c : ℂ) • w := by rw [map_sub, ef, eg, smul_sub]
  have ea := abs_eigen hk hs hc ew hna (by rw [← hat]; exact hb a) hy hy'
  have ey : K (a + w) = (c : ℂ) • (a + w) := by rw [map_add, ea, ew, smul_add]
  -- The positive and the negative part are orthogonal.
  have ho : (⟪a + w, a - w⟫_ℂ).re = 0 := halves_orthogonal hna
  have hq := support_commute hk hs hy ey
  set q := cut μ (support (a + w)) (support_measurable (a + w))
  have q₁ : q (a + w) = a + w := cut_support hy
  have q₂ : q (a - w) = 0 := cut_of_orthogonal hy hy' ho
  have q₃ : (2 : ℂ) • q w = a + w := by
    have h₁ : (2 : ℂ) • w = (a + w) - (a - w) := by rw [two_smul]; abel
    rw [← map_smul, h₁, map_sub, q₁, q₂, sub_zero]
  have small (h : a + w = 0) : f = g := by
    have h₁ : g = f + a := by
      have : w = -a := (neg_eq_of_add_eq_zero_right h).symm
      rw [show g = f - w by simp only [w]; abel, this, sub_neg_eq_add]
    have h₂ := zero_of_length hf ha (by rw [← h₁, hn])
    rw [h₁, h₂, add_zero]
  have large (h : a - w = 0) : f = g := by
    have h₁ : f = g + a := by
      rw [sub_eq_zero.mp h]
      simp only [w]
      abel
    have h₂ := zero_of_length hg ha (by rw [← h₁, hn])
    rw [h₁, h₂, add_zero]
  have hqw : q w = q f - q g := map_sub q f g
  rcases af _ _ hq with h₁ | h₁ <;> rcases ag _ _ hq with h₂ | h₂
  · refine large ?_
    rw [hqw, show q f = f from h₁, show q g = g from h₂, two_smul] at q₃
    have : w + w = a + w := q₃
    rw [add_right_cancel this, sub_self]
  · exfalso
    rw [hqw, show q f = f from h₁, show q g = 0 from h₂, sub_zero] at q₃
    have h₃ : (2 : ℂ) • g = a - w := by
      have h₄ : (2 : ℂ) • g = (2 : ℂ) • f - (2 : ℂ) • w := by rw [← smul_sub]; simp only [w]; congr 1; abel
      rw [h₄, q₃, two_smul]
      abel
    have h₅ : (⟪(2 : ℂ) • f, (2 : ℂ) • g⟫_ℂ).re = 0 := by rw [q₃, h₃]; exact ho
    rw [inner_smul_left, inner_smul_right, ← mul_assoc,
      show (starRingEnd ℂ) 2 * 2 = ((4 : ℝ) : ℂ) by rw [Complex.conj_ofNat]; norm_num, Complex.re_ofReal_mul] at h₅
    linarith
  · refine small (zero_of_both hy ?_)
    rw [hqw, show q f = 0 from h₁, show q g = g from h₂, zero_sub, smul_neg] at q₃
    rw [← q₃, neg_neg, two_smul]
    exact positive_add hg hg
  · refine small ?_
    rw [hqw, show q f = 0 from h₁, show q g = 0 from h₂, sub_zero, smul_zero] at q₃
    exact q₃.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
