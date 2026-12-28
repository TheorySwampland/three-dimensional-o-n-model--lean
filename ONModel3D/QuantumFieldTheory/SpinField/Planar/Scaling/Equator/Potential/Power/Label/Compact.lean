module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Band
import Mathlib.Tactic.Linarith

/-! Control on each bounded set of absolute labels, including times
before the fixed-angle radial bound is in force. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- Logarithmic growth on a fixed bounded set of log radii. -/
def Envelope (M : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioc 0 B, ∀ x y : ℝ,
    |x| ≤ R → |y| ≤ R → |M u x y| ≤ C * (1 + |Real.log u|)

variable {M U : ℝ → ℝ → ℝ → ℝ} {B R : ℝ}
  {b : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {T J : ℕ → ℝ → ℝ → ℝ}

private theorem bounded (hv : Variation T G J) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, |s| ≤ R → retreat G (2 * R) s ≤ D := by
  let f (s : ℝ) := max (-G 0 s) 0
  have hg := hv.integrable 0 0 (-R - 2 * R) R
  simp only [zero_add] at hg
  have hi : IntervalIntegrable f volume (-R - 2 * R) R :=
    intervalIntegrable_iff.mpr (hg.def'.neg.sup (integrable_zero _ _ _))
  refine ⟨∫ u in (-R - 2 * R)..R, f u, intervalIntegral.integral_nonneg (by linarith only [hR] : -R - 2 * R ≤ R)
    (f := f) (fun _ _ => le_max_right _ _), ?_⟩
  intro s hs
  change (∫ u in -(2 * R)..(0 : ℝ), f (s + u)) ≤ _
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  exact intervalIntegral.integral_mono_interval (by linarith only [(abs_le.mp hs).1])
    (by linarith only [hR]) (abs_le.mp hs).2 (.of_forall fun _ => le_max_right _ _) hi

theorem Linear.compact (h : Linear T) (hv : Variation T G J)
    (ho : ∀ k s, G 0 s ≤ G k s) (hw : ∀ k u v, 0 ≤ J k u v) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k x y, |x| ≤ R → |y| ≤ R → |T k x y| ≤ A * ((k : ℝ) + 1) := by
  obtain ⟨A, ha, hd⟩ := h.band hv ho hw
  obtain ⟨D, hD, hb⟩ := bounded hv hR
  have hp := (half_pos Real.pi_pos).le
  have hq := mul_nonneg hp hD
  refine ⟨A + Real.pi / 2 * D, add_nonneg ha hq, ?_⟩
  intro k x y hx hy
  have hmax : |max x y| ≤ R := abs_le.mpr ⟨(abs_le.mp hx).1.trans (le_max_left _ _),
    max_le (abs_le.mp hx).2 (abs_le.mp hy).2⟩
  have hl := (abs_sub _ _).trans (add_le_add hx hy)
  refine (hd k (2 * R) x y (by linarith only [hl])).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hb _ hmax) hp).trans
    (le_mul_of_one_le_right hq (le_add_of_nonneg_left (Nat.cast_nonneg k))))

theorem Linear.envelope (h : Linear (M ∘ b)) (hs : Sector M U B)
    (hb : Aperture b B) (hg : Geometric b B) (hv : Variation (M ∘ b) G J)
    (ho : ∀ k s, G 0 s ≤ G k s) (hw : ∀ k u v, 0 ≤ J k u v) : Envelope M B := by
  intro R hR
  obtain ⟨A, ha, hc⟩ := h.compact hv ho hw hR
  obtain ⟨D, hd, hi⟩ := hg.index hb
  refine ⟨A * D, mul_nonneg ha hd, ?_⟩
  intro u hu x y hx hy
  obtain ⟨k, hk, hu', hn⟩ := hi u hu
  have h₁ := hs.order x y (hb.valid (k+1)) hu hk
  have h₂ := hs.order x y hu (hb.valid k) hu'
  have hl := (abs_le.mp (hc (k+1) x y hx hy)).1
  have hr := (abs_le.mp (hc k x y hx hy)).2
  simp only [Function.comp_apply, Nat.cast_succ] at hl hr
  have hh := mul_le_mul_of_nonneg_left hn ha
  exact abs_le.mpr ⟨by linarith only [hl, h₁, hh], by linarith only [hr, h₂, hh, ha]⟩

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
