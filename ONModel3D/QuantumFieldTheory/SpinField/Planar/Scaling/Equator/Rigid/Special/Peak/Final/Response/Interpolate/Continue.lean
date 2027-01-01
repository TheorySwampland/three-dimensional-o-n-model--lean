module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Interpolate.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep coefficient control for each successive right quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Difference

variable {A B C D K p r ε t : ℝ} {f g : ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ}

open Interpolate (Increment Controlled forward)

theorem continue_control (hp : 0 < p) :
    ∃ H ≥ (1:ℝ), ∀ {A C : ℝ} {f : ℝ → ℝ}, 0 ≤ C → Controlled C p f →
      Tendsto (shift f A) (𝓝[>] 0) (𝓝 A) → Controlled (H*C) (2*p) (shift f A) := by
  obtain ⟨H,hH,h⟩ := slot_error hp
  refine ⟨H,hH,?_⟩
  intro A C f hc hf hl r hr
  have hr₀ := hr.1
  have hr' : r^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ hr.1.le hr.2⟩
  obtain ⟨g,hg,hg'⟩ := hf _ hr'
  obtain ⟨B,hb,hb'⟩ := series_shift hg
  have he := h hc hr' hf ⟨hg,hg'⟩
  refine ⟨_,hb.mono ?_,fun t ht => ?_⟩
  · rw [← rpow_natCast,← rpow_mul hr₀.le]
    push_cast
    rw [mul_neg]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc hH) (by positivity)
  have hlim : Tendsto (shift (fun x => f x-g x) (A-B)) (𝓝[>] 0) (𝓝 (A-B)) := by
    refine (hl.sub hb').congr' (.of_forall fun x => ?_)
    by_cases hx : x = 0
    · simp [shift,hx]
    simp only [shift,ite_eq_right hx]
    ring
  have ha := estimate he hlim ht
  rw [show (r^2)^(1/2:ℝ) = r by rw [← Real.sqrt_eq_rpow,Real.sqrt_sq hr.1.le]] at ha
  rw [abs_sub_comm,← show shift (fun x => f x-g x) (A-B) t = shift f A t - shift g B t by
    by_cases ht' : t = 0
    · simp [shift,ht']
    simp only [shift,ite_eq_right ht']
    ring]
  exact ha

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
