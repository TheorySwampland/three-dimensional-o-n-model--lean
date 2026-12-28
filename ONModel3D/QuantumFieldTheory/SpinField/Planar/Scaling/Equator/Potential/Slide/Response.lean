module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Shift
import Mathlib.Tactic.Linarith

/-! The local L¹ radial limit controls both contributions to a moving
shoulder, including the signed term at the original radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

open Pressure (stretch continuous_stretch)

variable {g : ℝ → ℝ → ℝ} {t b d : ℕ → ℝ} {f : ℝ → ℝ} {B : ℝ}
  {T : ℝ}

/-- Read the unaveraged radial observable at the chosen opening and
translate it by the logarithmic time of the mesh. -/
def value (g : ℝ → ℝ → ℝ) (d t : ℕ → ℝ) (z : ℕ × ℕ) (s : ℝ) :=
  g (d z.1) (t z.2 + s)

private theorem delayed_error (D : Delay) {u v : ℝ → ℝ} {s C : ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (he : ∀ x ∈ Icc s (s + D.length), |u x - v x| ≤ C) :
    |D.average u s - D.average v s| ≤ C := by
  rw [← D.average_sub hu hv]
  have h₁ := D.average_le (continuous_const (y := -C)) (hu.sub hv) s
    (fun x hx => (abs_le.mp (he x hx)).1)
  have h₂ := D.average_le (hu.sub hv) (continuous_const (y := C)) s
    (fun x hx => (abs_le.mp (he x hx)).2)
  rw [D.average_const] at h₁ h₂
  exact abs_le.mpr ⟨h₁, h₂⟩

private theorem stretch_error (A : Shoulder) {q : ℝ → ℝ} {a : ℕ}
    (hf : ∀ n, IntegrableOn f (band n)) (hq : ∀ n, IntegrableOn q (band n))
    (ha : T + (A.delayAt 2 ⟨zero_le_two, le_rfl⟩).length ≤ a) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |stretch A (velocity q) s - stretch A (velocity f) s| ≤
      Real.pi * mass a (fun x => q x - f x) := by
  let D := A.delayAt 2 ⟨zero_le_two, le_rfl⟩
  let Q x := ∫ u in (0 : ℝ)..x, velocity q u
  let F x := ∫ u in (0 : ℝ)..x, velocity f u
  have hp (x : ℝ) (hx : x ∈ Icc s (s + D.length)) :
      |Q x - F x| ≤ Real.pi * mass a (fun r => q r - f r) := by
    apply primitive_error hf hq
    rw [abs_of_nonneg (hs.1.trans hx.1)]
    exact hx.2.trans ((add_le_add hs.2 le_rfl).trans ha)
  have h₁ := delayed_error D (intervalIntegral.continuous_primitive (velocity_interval hq) 0)
    (intervalIntegral.continuous_primitive (velocity_interval hf) 0) hp
  have h₂ := hp s ⟨le_rfl, le_add_of_nonneg_right D.nonneg⟩
  change |(D.average Q s - Q s) / 2 - (D.average F s - F s) / 2| ≤ _
  change |D.average Q s - D.average F s| ≤ _ at h₁
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2],
    by linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]⟩

theorem Profile.eventually_integrable (h : Profile g t f B)
    (hd : Tendsto d atTop (𝓝[>] 0)) :
    ∀ᶠ z in angles, ∀ n, IntegrableOn (value g d t z) (band n) := by
  rw [eventually_curry_iff]
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    (hd.mono_right nhdsWithin_le_nhds).eventually_le_const h.positive] with k hk hk'
  exact .of_forall fun i n => h.integrable (d k) ⟨hk, hk'⟩ (t i) n

theorem Profile.test_limit (h : Profile g t f B) (hd : Tendsto d atTop (𝓝[>] 0))
    (T : ℝ) (n : ℕ) :
    Tendsto (fun z => tested (velocity (value g d t z)) T n) angles
      (𝓝 (tested (velocity f) T n)) := by
  obtain ⟨a, ha⟩ := exists_nat_ge |T|
  have hl := (h.limit _ hd a).const_mul Real.pi
  rw [mul_zero] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [h.eventually_integrable hd] with z hz
  rw [Real.norm_eq_abs]
  exact test_error h.limit_integrable hz n ha

theorem Profile.stretch_limit (h : Profile g t f B) (A : Shoulder)
    (hd : Tendsto d atTop (𝓝[>] 0)) (hT : 0 < T) (n : ℕ) :
    Tendsto (fun z => tested (stretch A (velocity (value g d t z))) T n) angles
      (𝓝 (tested (stretch A (velocity f)) T n)) := by
  obtain ⟨a, ha⟩ := exists_nat_ge (T + (A.delayAt 2 ⟨zero_le_two, le_rfl⟩).length)
  have hl := ((h.limit _ hd a).const_mul Real.pi).mul_const T
  rw [mul_zero, zero_mul] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [h.eventually_integrable hd] with z hz
  rw [Real.norm_eq_abs]
  exact uniform_test (continuous_stretch A (velocity_interval hz))
    (continuous_stretch A (velocity_interval h.limit_integrable)) hT n
    (fun _ hs => stretch_error A h.limit_integrable hz ha hs)

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
