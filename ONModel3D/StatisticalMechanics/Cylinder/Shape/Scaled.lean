module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Span
import Mathlib.Tactic

/-! A bounded regular contribution with vanishing large-field tail has negligible integral after multiplication by the lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Set
open scoped Topology

variable {a b : ℕ+ → ℝ} {f u : ℕ+ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ}

theorem segment_le {x y B D : ℝ} {p q : ℝ → ℝ} (hx : 0 < x) (hy : x < y)
    (h : ∀ t ∈ Icc x y, HasDerivAt p (g t + q t) t)
    (hg : ∀ t ∈ Icc x y, |g t| ≤ B) (hq : ∀ t ∈ Icc x y, |q t| ≤ D) :
    |p x - p y| ≤ (B + D) * y := by
  obtain ⟨t,ht,he⟩ := secant h hy
  rw [abs_sub_comm, he]
  have hi := Ioo_subset_Icc_self ht
  have hm := (abs_add_le (g t) (q t)).trans (add_le_add (hg t hi) (hq t hi))
  exact (mul_le_mul_of_nonneg_left (sub_le_self y hx.le) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hm (hx.trans hy).le)

theorem Span.scaled (h : Span a b)
    (hd : ∀ L t, 0 < t → HasDerivAt (f L) (g t + u L t) t)
    (hg : ∀ t, 0 < t → |g t| ≤ C) (hl : Tendsto g atTop (𝓝 0))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in widths, ∀ t ∈ Icc (a L) (b L), |u L t| ≤ ε) :
    Tendsto (fun L => a L * (f L (a L) - f L (b L))) widths (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hq : 0 < ε/4 := by positivity
  have ht := hl.abs
  rw [abs_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually_le_const hq)
  let R := max 1 M
  have hR : 1 ≤ R := le_max_left _ _
  have ha := h.left.mul_const ((C + ε/4)*R)
  rw [zero_mul] at ha
  filter_upwards [h.positive,h.product,h.far.eventually_gt_atTop R,
    ha.eventually_lt_const hq,hu _ hq] with L hL hP hB h₁ h₂
  have hr := hL.2.1.trans_le hR
  have h₃ := segment_le (p := f L) (g := g) (q := u L) hL.1 hr
    (fun t h' => hd L t (hL.1.trans_le h'.1))
    (fun t h' => hg t (hL.1.trans_le h'.1))
    (fun t h' => h₂ t ⟨h'.1,h'.2.trans hB.le⟩)
  have h₄ := segment_le (p := f L) (g := g) (q := u L) (hL.1.trans hr) hB
    (fun t h' => hd L t ((hL.1.trans hr).trans_le h'.1))
    (fun t h' => hM t ((le_max_right _ _).trans h'.1))
    (fun t h' => h₂ t ⟨hr.le.trans h'.1,h'.2⟩)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hL.1]
  have h₅ := (abs_sub_le (f L (a L)) (f L R) (f L (b L))).trans (add_le_add h₃ h₄)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₅ hL.1.le,mul_le_mul_of_nonneg_left hP he.le,he]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
