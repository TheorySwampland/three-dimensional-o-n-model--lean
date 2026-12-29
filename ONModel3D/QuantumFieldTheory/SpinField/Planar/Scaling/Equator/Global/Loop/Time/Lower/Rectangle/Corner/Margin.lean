module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The strict margin on each compact dominance arc persists for
nearby complex times and a common cone slope strictly larger than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Set Metric

def Room (p : ℝ) (z w s : ℂ) : Prop :=
  p * Real.sqrt (w.im ^ 2 + s.im ^ 2) ≤ z.re

private theorem margin_on {K : Set ℝ} {Z W Q : ℝ → ℂ} {d : ℝ}
    (hK : IsCompact K) (hZ : Continuous Z) (hW : Continuous W) (hQ : Continuous Q) (hd : 0 ≤ d)
    (hstrict : ∀ t ∈ K, 0 < (Z t).re ∧ (W t).im ^ 2 + d ^ 2 * (Q t).re ^ 2 < (Z t).re ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, |e| ≤ δ → ∀ s : ℂ, |s.re| ≤ δ → |s.im| ≤ d →
      ∀ t ∈ K, Room (1 + e) (Z t) (W t) (s * Q t) := by
  let E : Set (ℝ × ℝ) := {(0, 0)}
  let C : Set (ℝ × ℝ) := K ×ˢ Icc (-d) d
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {v |
    (1 + v.1.1) * Real.sqrt ((W v.2.1).im ^ 2 +
      (((v.1.2 : ℂ) + (v.2.2 : ℂ) * Complex.I) * Q v.2.1).im ^ 2) < (Z v.2.1).re}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hsub : E ×ˢ C ⊆ U := by
    rintro ⟨u, t, y⟩ ⟨he, ht, hy⟩
    have hu : u = (0, 0) := mem_singleton_iff.mp he
    subst u
    have hy' : y ^ 2 ≤ d ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg y) hd).mpr (abs_le.mpr hy)
    have hs := (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hy' (sq_nonneg (Q t).re))).trans_lt (hstrict t ht).2
    change (1 + (0 : ℝ)) * Real.sqrt ((W t).im ^ 2 +
      ((((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Q t).im ^ 2) < (Z t).re
    have him : ((((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Q t).im = y * (Q t).re := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [add_zero, one_mul, him, mul_pow]
    exact (Real.sqrt_lt' (hstrict t ht).1).mpr hs
  obtain ⟨O, V, ho, _, hO, hV, hOV⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.prod isCompact_Icc) hU hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho (0, 0) (hO (mem_singleton _))
  refine ⟨δ / 2, half_pos hδ, fun e he s hre him t ht => ?_⟩
  have hpair : (e, s.re) ∈ ball (0 : ℝ × ℝ) δ := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨he.trans_lt (half_lt_self hδ), hre.trans_lt (half_lt_self hδ)⟩
  have hty : (t, s.im) ∈ C := ⟨ht, abs_le.mp him⟩
  have hval : ((e, s.re), (t, s.im)) ∈ U := hOV ⟨hball hpair, hV hty⟩
  change (1 + e) * Real.sqrt ((W t).im ^ 2 +
    (((s.re : ℂ) + (s.im : ℂ) * Complex.I) * Q t).im ^ 2) < (Z t).re at hval
  rw [Complex.re_add_im] at hval
  exact hval.le

theorem margin {a b d r θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hr : d / distance a b < r) (hr' : r < 1) (_ht : 0 < θ) (_ht' : θ < Real.pi)
    (hx : ∀ t ∈ Icc (-θ) θ, B a b r (circle t) ≤ A a b r (circle t))
    (hy : ∀ t ∈ Icc θ (2 * Real.pi - θ), A a b r (circle t) ≤ B a b r (circle t)) :
    ∃ p δ : ℝ, 1 < p ∧ 0 < δ ∧ ∀ s : ℂ, |s.re| ≤ δ → |s.im| ≤ d →
      (∀ t ∈ Icc (-θ) θ, Room p (z a r (circle t)) (w b r (circle t)) (s * P a b (circle t))) ∧
      (∀ t ∈ Icc θ (2 * Real.pi - θ),
        Room p (w b r (circle t)) (z a r (circle t)) (s * P a b (circle t))) := by
  have hr₀ : 0 < r := (div_pos hd (distance_pos ha)).trans hr
  have hc : Continuous circle := by unfold circle; fun_prop
  have hZ : Continuous (fun t => z a r (circle t)) := by unfold z; fun_prop
  have hW : Continuous (fun t => w b r (circle t)) := by unfold w; fun_prop
  have hQ : Continuous (fun t => P a b (circle t)) :=
    continuousOn_univ.mp ((continuousOn_P ha hb).comp hc.continuousOn
      (fun t _ => by simp only [mem_closedBall, dist_zero_right, circle_norm, le_refl]))
  obtain ⟨δx, hδx, hX⟩ := margin_on (K := Icc (-θ) θ) isCompact_Icc hZ hW hQ hd.le (by
    intro t ht
    have h := boundary_lt ha hb hd hr hr' (circle_norm t)
    rw [max_eq_left (hx t ht), A] at h
    exact ⟨(interior_pos ha hb hr₀.le hr' (circle_norm t).le).1, by linarith only [h]⟩)
  obtain ⟨δy, hδy, hY⟩ := margin_on (K := Icc θ (2 * Real.pi - θ)) isCompact_Icc hW hZ hQ hd.le (by
    intro t ht
    have h := boundary_lt ha hb hd hr hr' (circle_norm t)
    rw [max_eq_right (hy t ht), B] at h
    exact ⟨(interior_pos ha hb hr₀.le hr' (circle_norm t).le).2.1, by linarith only [h]⟩)
  let δ := min δx δy
  have hδ : 0 < δ := lt_min hδx hδy
  have h₁ : δ ≤ δx := min_le_left _ _
  have h₂ : δ ≤ δy := min_le_right _ _
  refine ⟨1 + δ, δ, lt_add_of_pos_right _ hδ, hδ, fun s hre him => ?_⟩
  exact ⟨hX δ (by rw [abs_of_pos hδ]; exact h₁) s (hre.trans h₁) him,
    hY δ (by rw [abs_of_pos hδ]; exact h₂) s (hre.trans h₂) him⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
