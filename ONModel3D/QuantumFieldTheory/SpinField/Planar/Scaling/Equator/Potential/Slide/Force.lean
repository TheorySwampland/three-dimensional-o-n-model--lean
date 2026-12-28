module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Response
import Mathlib.Tactic.Ring

/-! The signed force and the isolated shoulder from adjacent-angle
comparisons. No limit of the derivative of the disk is used separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

open Pressure (stretch)

/-- Signed force and work estimates after testing in time and over
the two shoulder labels. The diagonal force has the common half-disk
derivative removed. The same derivative has been removed from the
single-shoulder sine integral before comparing at the two angles. -/
structure Force (A : Shoulder) (g : ℝ → ℝ → ℝ) (b t : ℕ → ℝ) (T : ℝ) (n : ℕ) where
  base : ℕ → ℝ
  far : ℕ → ℝ
  same : ℕ × ℕ → ℝ
  diagonal : ℝ → ℕ → ℝ
  work : ℕ × ℕ → ℝ
  single : ℝ × ℕ × ℕ → ℝ
  secant : ∃ (a : ℕ) (C : ℝ), ∀ᶠ z in angles,
    |same z - ((far z.2 - base z.2) / 2 -
      tested (stretch A (velocity (value g b t z))) T n)| ≤ C * cost g a (b z.1) (t z.2)
  point : ∃ (a : ℕ) (C : ℝ), ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i,
    |diagonal u i + A.delay.coefficient * tested (velocity (fun s => g u (t i + s))) T n| ≤
      C * cost g a u (t i)
  positive : ∃ (a : ℕ) (C : ℝ), ∀ᶠ z in angles,
    |work z| ≤ C * cost g a (b z.1) (t z.2)
  sine : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ K : ℝ, ∀ᶠ z in angles,
    diagonal (b z.1) z.2 - K * work z ≤ single (r, z) ∧
    single (r, z) ≤ Real.cos (r * b z.1) * diagonal (r * b z.1) z.2

variable {g : ℝ → ℝ → ℝ} {t b d : ℕ → ℝ} {f : ℝ → ℝ} {B T : ℝ}
  {A : Shoulder} {n : ℕ}

namespace Force

variable (H : Force A g b t T n)

theorem work_limit (h : Profile g t f B)
    (hb : Tendsto b atTop (𝓝[>] 0)) : Tendsto H.work angles (𝓝 0) := by
  obtain ⟨a, C, hu⟩ := H.positive
  have hl := (h.cost_limit hb a).const_mul C
  rw [mul_zero] at hl
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hu) hl

theorem diagonal_limit (h : Profile g t f B)
    (hd : Tendsto d atTop (𝓝[>] 0)) :
    Tendsto (fun z : ℕ × ℕ => H.diagonal (d z.1) z.2) angles
      (𝓝 (-(A.delay.coefficient * tested (velocity f) T n))) := by
  obtain ⟨a, C, hu⟩ := H.point
  have hl := (h.cost_limit hd a).const_mul C
  rw [mul_zero] at hl
  have he : Tendsto (fun z : ℕ × ℕ => H.diagonal (d z.1) z.2 +
      A.delay.coefficient * tested (velocity (value g d t z)) T n) angles (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hl
    rw [eventually_curry_iff]
    filter_upwards [hd.eventually hu] with k hk
    exact .of_forall fun i => (Real.norm_eq_abs _).le.trans (hk i)
  simpa only [add_sub_cancel_right, zero_sub] using
    he.sub ((h.test_limit hd T n).const_mul A.delay.coefficient)

theorem same_limit (h : Profile g t f B)
    (hb : Tendsto b atTop (𝓝[>] 0)) (hT : 0 < T) :
    Tendsto (fun z => H.same z - ((H.far z.2 - H.base z.2) / 2 -
      tested (stretch A (velocity f)) T n)) angles (𝓝 0) := by
  obtain ⟨a, C, hu⟩ := H.secant
  have hl := (h.cost_limit hb a).const_mul C
  rw [mul_zero] at hl
  have he : Tendsto (fun z => H.same z - ((H.far z.2 - H.base z.2) / 2 -
      tested (stretch A (velocity (value g b t z))) T n)) angles (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hu) hl
  have ht := (he.sub (h.stretch_limit A hb hT n)).add_const (tested (stretch A (velocity f)) T n)
  rw [zero_sub, neg_add_cancel] at ht
  exact ht.congr fun z => by ring

/-- First keep the ratio fixed. This allows its comparison coefficient
to grow without affecting the vanishing of the same-sign work. -/
theorem isolated_limit (h : Profile g t f B)
    (hb : Tendsto b atTop (𝓝[>] 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun z =>
      H.single (r, z) + A.delay.coefficient * tested (velocity f) T n) angles (𝓝 0) := by
  filter_upwards [H.sine, self_mem_nhdsWithin] with r hr hp
  obtain ⟨K, hk⟩ := hr
  have hx := shrink hb (show 0 < r from hp)
  have hy : Tendsto (fun z : ℕ × ℕ => Real.cos (r * b z.1)) angles (𝓝 1) := by
    rw [← Real.cos_zero]
    exact Real.continuous_cos.continuousAt.tendsto.comp
      ((hx.mono_right nhdsWithin_le_nhds).comp (tendsto_fst.mono_left curry_le_prod))
  have h₁ := (H.diagonal_limit h hb).sub ((H.work_limit h hb).const_mul K)
  have h₂ := hy.mul (H.diagonal_limit h hx)
  rw [mul_zero, sub_zero] at h₁
  rw [one_mul] at h₂
  have hq : Tendsto (fun z => H.single (r, z)) angles
      (𝓝 (-(A.delay.coefficient * tested (velocity f) T n))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      (hk.mono fun _ h' => h'.1) (hk.mono fun _ h' => h'.2)
  simpa only [neg_add_cancel] using hq.add_const (A.delay.coefficient * tested (velocity f) T n)

end Force

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
