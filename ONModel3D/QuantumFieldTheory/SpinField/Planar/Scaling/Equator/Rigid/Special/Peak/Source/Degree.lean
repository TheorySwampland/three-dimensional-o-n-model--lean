module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-sided power bound fixes the radial energy without any
uniform spectral isolation. The norm square at the geometric midpoint
is the inner product of the endpoint vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Set Real Peak.Wall.Width
open Thermal.Dose.Transport.Physical (Heats radial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x : ℝ → H} {n : ℕ} {B : ℝ}

private def weighted (n : ℕ) (x : ℝ → H) (s : ℝ) : H := s ^ n • x s

private theorem middle_ordered (hh : Heats J l p) (h : Coherent J l p x)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hm : c ^ 2 = a * b) :
    ⟪weighted n x a, weighted n x b⟫_ℝ = ‖weighted n x c‖ ^ 2 := by
  have hb := ha.trans_le hab
  have hal : a ≤ c := le_of_sq_le_sq
    (by rw [hm, sq]; exact mul_le_mul_of_nonneg_left hab ha.le) hc.le
  have hlb : c ≤ b := le_of_sq_le_sq
    (by rw [hm, sq]; exact mul_le_mul_of_nonneg_right hab hb.le) hb.le
  have hr : a / c ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ha hc, div_le_one_of_le₀ hal hc.le⟩
  have hv : ⟪x a, x b⟫_ℝ = ⟪x c, x c⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, h hc hlb,
      show c / b = a / c from (div_eq_div_iff hb.ne' hc.ne').mpr (by rwa [← sq]),
      hh.radial_symmetric hr, ← h ha hal]
  rw [← real_inner_self_eq_norm_sq]
  simp only [weighted, real_inner_smul_left, real_inner_smul_right, hv, ← mul_assoc, ← mul_pow]
  rw [mul_comm b a, ← sq, hm]

private theorem middle (hh : Heats J l p) (h : Coherent J l p x)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : c ^ 2 = a * b) :
    ⟪weighted n x a, weighted n x b⟫_ℝ = ‖weighted n x c‖ ^ 2 := by
  rcases le_total a b with hab | hba
  · exact middle_ordered hh h ha hab hc hm
  rw [real_inner_comm]
  exact middle_ordered hh h hb hba hc (hm.trans (mul_comm _ _))

theorem power_constant (hh : Heats J l p) (h : Coherent J l p x)
    (hB : ∀ s > 0, s ^ n * ‖x s‖ ≤ B) {a : ℝ} (ha : 0 < a) :
    a ^ n • x a = x 1 := by
  let y := weighted n x
  let S := (fun s => ‖y s‖ ^ 2) '' Ioi (0 : ℝ)
  have hs : BddAbove S := by
    refine ⟨B ^ 2, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show y s = s ^ n • x s from rfl, norm_smul, Real.norm_of_nonneg (pow_nonneg hs.le n)]
    exact hB s hs
  have hi (s : ℝ) (hs' : 0 < s) : ‖y s‖ ^ 2 ≤ sSup S := le_csSup hs ⟨s, hs', rfl⟩
  have top (s : ℝ) (hs' : 0 < s) : ‖y s‖ ^ 2 = sSup S := by
    refine le_antisymm (hi s hs') ?_
    have ht : sSup S ≤ (‖y s‖ ^ 2 + sSup S) / 2 := by
      refine csSup_le ⟨_, s, hs', rfl⟩ ?_
      rintro _ ⟨c, hc, rfl⟩
      have hc' : 0 < c := hc
      let b := c ^ 2 / s
      have hb : 0 < b := by unfold b; positivity
      have hm : ⟪y s, y b⟫_ℝ = ‖y c‖ ^ 2 := middle hh h hs' hb hc'
        (mul_div_cancel₀ (c ^ 2) hs'.ne').symm
      have hd := sq_nonneg ‖y s - y b‖
      rw [norm_sub_sq_real, hm] at hd
      change ‖y c‖ ^ 2 ≤ _
      linarith only [hd, hi b hb]
    linarith only [ht]
  have hm : ⟪y a, y 1⟫_ℝ = ‖y (sqrt a)‖ ^ 2 :=
    middle hh h ha one_pos (sqrt_pos.mpr ha) (by rw [sq_sqrt ha.le, mul_one])
  have hv : ‖y a - y 1‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hm, top _ ha, top _ one_pos, top _ (sqrt_pos.mpr ha)]
    ring
  simpa only [y, weighted, one_pow, one_smul] using
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))

theorem radial_degree (hh : Heats J l p) (h : Coherent J l p x)
    (hB : ∀ s > 0, s ^ n * ‖x s‖ ≤ B) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    radial J l p r (x 1) = r ^ n • x 1 := by
  have hr' : 1 ≤ r⁻¹ := one_le_inv₀ hr.1 |>.mpr hr.2
  have he := h one_pos hr'
  rw [one_div, inv_inv] at he
  have hp := power_constant hh h hB (inv_pos.mpr hr.1)
  rw [inv_pow] at hp
  rw [← he]
  exact (inv_smul_eq_iff₀ (pow_ne_zero n hr.1.ne')).mp hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
