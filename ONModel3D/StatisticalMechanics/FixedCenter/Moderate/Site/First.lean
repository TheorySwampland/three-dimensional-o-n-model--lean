module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Split
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The coordinate along the field of an unread pendant with a factor which reads one
outer coordinate, moderate.md, section 4. Both this mean and the equal charge part are
compared with integrals over the sphere, with absolute constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) {R : Finset (Vertex T)}
  (σ : Vertex T → Spin N) (hx : .inr x ∉ R) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
  (hh : 0 ≤ h) (hh1 : h ≤ 1)

theorem two_le_dimension (hac : a ≠ c) : (2 : ℝ) ≤ (N : ℕ) := by
  have h3 := a.isLt
  have h4 := c.isLt
  have h5 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h2 : 2 ≤ (N : ℕ) := by omega
  exact_mod_cast h2

variable (β s h) in
/-- The predicted magnetization of the pendant at `x`. -/
def gaze (R : Finset (Vertex T)) : ℝ := seen β p s h x hab R σ fun t => t.val a

include hx hβ hs hs1 hh hh1 in
theorem gaze_mul_bounds :
    Real.exp (-2) * (pull β p s h x hab R σ / (N : ℕ)) ≤
        gaze β p s h x hab σ R * total β p s h x hab R σ ∧
      gaze β p s h x hab σ R * total β p s h x hab R σ ≤
        Real.exp 5 * (pull β p s h x hab R σ / (N : ℕ)) := by
  have hz := total_pos (β := β) p x hab σ (R := R) hs hs1 hh hh1
  have hb := odd_bounds p x hab R σ hβ hs hs1 hh hh1 (β := β)
  have ho := sphere_integrable (continuous_odd (β := β) (s := s) (h := h) p x hab R σ)
  have hq := sphere_integrable ((continuous_spin (N := N) a).pow 2)
  have he : gaze β p s h x hab σ R * total β p s h x hab R σ =
      ∫ t, odd β p s h x hab R σ t ∂sphereLaw N := by
    have h1 := seen_odd (β := β) (s := s) (h := h) p x hab σ hx (φ := fun _ => 1)
      continuous_const fun _ => rfl
    simp only [mul_one, one_mul] at h1
    rw [gaze, h1, div_mul_cancel₀ _ hz.ne']
  rw [he, div_eq_mul_one_div, ← integral_sq a, ← mul_assoc, ← mul_assoc, ← integral_const_mul,
    ← integral_const_mul]
  exact ⟨integral_mono (hq.const_mul _) ho fun t => (hb t).1,
    integral_mono ho (hq.const_mul _) fun t => (hb t).2⟩

include hh hβ in
theorem pull_nonneg : 0 ≤ pull β p s h x hab R σ :=
  add_nonneg (lean_nonneg p x hab R σ hβ hh) (mul_nonneg hh (mass_pos β p s h x hab R σ).le)

include hx hβ hs hs1 hh hh1 in
theorem gaze_lower : Real.exp (-5) * h / (N : ℕ) ≤ gaze β p s h x hab σ R := by
  have hz := total_pos (β := β) p x hab σ (R := R) hs hs1 hh hh1
  have ht := (total_bounds (β := β) p x hab σ (R := R) hs hs1 hh hh1).2
  have h1 := (gaze_mul_bounds p x hab σ hx hβ hs hs1 hh hh1).1
  have hN : (0:ℝ) < (N : ℕ) := Nat.cast_pos.mpr N.pos
  have h2 := lean_nonneg (β := β) (s := s) (h := h) p x hab R σ hβ hh
  have e1 : Real.exp (-2) = Real.exp (-5) * Real.exp 3 := by
    rw [← Real.exp_add]
    norm_num
  refine le_of_mul_le_mul_right (le_trans ?_ h1) hz
  have h3 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Real.exp (-5) * h / (N : ℕ))
  refine h3.trans ?_
  rw [e1, pull, ← mul_div_assoc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have h4 := mul_nonneg (mul_pos (Real.exp_pos (-5)) (Real.exp_pos 3)).le h2
  linarith only [h4]

include hx hβ hs hs1 hh hh1 in
theorem gaze_nonneg : 0 ≤ gaze β p s h x hab σ R :=
  (by positivity : 0 ≤ Real.exp (-5) * h / (N : ℕ)).trans
    (gaze_lower p x hab σ hx hβ hs hs1 hh hh1)

variable {ψ : ℝ → ℝ}

theorem reflect_outer (hac : a ≠ c) (ψ : ℝ → ℝ) (t : Spin N) :
    ψ ((reflect a t).val c) = ψ (t.val c) := by rw [reflect_other t hac.symm]

include hx hβ hs hs1 hh hh1 in
/-- The coordinate along the field with a factor of one outer coordinate. -/
theorem first_bounds (hac : a ≠ c) (hψ : Continuous ψ) (h0 : ∀ y, 0 ≤ ψ y) :
    Real.exp (-7) * gaze β p s h x hab σ R *
        ∫ t, (1 - t.val c ^ 2) * ψ (t.val c) ∂sphereLaw N ≤
      seen β p s h x hab R σ (fun t => t.val a * ψ (t.val c)) ∧
    seen β p s h x hab R σ (fun t => t.val a * ψ (t.val c)) ≤
      Real.exp 8 * gaze β p s h x hab σ R *
        ∫ t, (1 - t.val c ^ 2) * ψ (t.val c) ∂sphereLaw N := by
  have hz := total_pos (β := β) p x hab σ (R := R) hs hs1 hh hh1
  have hb := odd_bounds p x hab R σ hβ hs hs1 hh hh1 (β := β)
  have hP := pull_nonneg (β := β) (s := s) (R := R) p x hab σ hβ hh
  have hg := gaze_mul_bounds p x hab σ hx hβ hs hs1 hh hh1
  have hN := two_le_dimension hac
  have hf : Continuous fun t : Spin N => ψ (t.val c) := hψ.comp (continuous_spin c)
  have ho : Integrable (fun t => ψ (t.val c) * odd β p s h x hab R σ t) (sphereLaw N) :=
    sphere_integrable (hf.mul (continuous_odd p x hab R σ))
  have hq : Integrable (fun t : Spin N => t.val a ^ 2 * ψ (t.val c)) (sphereLaw N) :=
    sphere_integrable (((continuous_spin a).pow 2).mul hf)
  let V := ∫ t : Spin N, t.val a ^ 2 * ψ (t.val c) ∂sphereLaw N
  have hV : 0 ≤ V := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (h0 _)
  have h1 : Real.exp (-2) * pull β p s h x hab R σ * V ≤
      ∫ t, ψ (t.val c) * odd β p s h x hab R σ t ∂sphereLaw N := by
    rw [← integral_const_mul]
    refine integral_mono (hq.const_mul _) ho fun t => ?_
    have := mul_le_mul_of_nonneg_left (hb t).1 (h0 (t.val c))
    linarith only [this]
  have h2 : ∫ t, ψ (t.val c) * odd β p s h x hab R σ t ∂sphereLaw N ≤
      Real.exp 5 * pull β p s h x hab R σ * V := by
    rw [← integral_const_mul]
    refine integral_mono ho (hq.const_mul _) fun t => ?_
    have := mul_le_mul_of_nonneg_left (hb t).2 (h0 (t.val c))
    linarith only [this]
  rw [seen_odd p x hab σ hx hf fun t => reflect_outer hac ψ t, integral_share hac hψ,
    le_div_iff₀ hz, div_le_iff₀ hz]
  let P := pull β p s h x hab R σ
  let n : ℝ := (N : ℕ)
  have hn : 0 < n := zero_lt_two.trans_le hN
  have hr : (n - 1) / n ≤ 1 := by
    rw [div_le_one hn]
    linarith only
  have hr' : 1 / 2 ≤ (n - 1) / n := by
    rw [div_le_div_iff₀ two_pos hn]
    change 2 ≤ n at hN
    linarith only [hN]
  have hn1 : 0 ≤ n - 1 := by
    change 2 ≤ n at hN
    linarith only [hN]
  have e1 : Real.exp (-2) = Real.exp (-7) * Real.exp 5 := by
    rw [← Real.exp_add]
    norm_num
  have e2 : Real.exp 5 * Real.exp 1 = Real.exp 8 * Real.exp (-2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have e3 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith only [this]
  constructor
  · refine le_trans ?_ h1
    have h3 := mul_le_mul_of_nonneg_left hg.2
      (mul_nonneg (Real.exp_pos (-7)).le (mul_nonneg hn1 hV))
    have h4 := mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg (Real.exp_pos (-2)).le hP) hV)
    calc
      _ = Real.exp (-7) * ((n - 1) * V) *
          (gaze β p s h x hab σ R * total β p s h x hab R σ) := by ring
      _ ≤ Real.exp (-7) * ((n - 1) * V) * (Real.exp 5 * (P / n)) := h3
      _ = Real.exp (-2) * P * V * ((n - 1) / n) := by
        rw [e1]
        ring
      _ ≤ _ := by simpa only [mul_one] using h4
  · refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hg.1
      (mul_nonneg (Real.exp_pos 8).le (mul_nonneg hn1 hV))
    have h5 : 1 ≤ Real.exp 1 * ((n - 1) / n) := by
      have := mul_le_mul e3 hr' (by norm_num) (Real.exp_pos 1).le
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (Real.exp_pos 5).le hP) hV)
    calc
      _ ≤ Real.exp 5 * P * V * (Real.exp 1 * ((n - 1) / n)) := by
        simpa only [mul_one] using h4
      _ = (Real.exp 5 * Real.exp 1) * P * V * ((n - 1) / n) := by ring
      _ = Real.exp 8 * ((n - 1) * V) * (Real.exp (-2) * (P / n)) := by
        rw [e2]
        ring
      _ ≤ Real.exp 8 * ((n - 1) * V) * (gaze β p s h x hab σ R * total β p s h x hab R σ) := h3
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
