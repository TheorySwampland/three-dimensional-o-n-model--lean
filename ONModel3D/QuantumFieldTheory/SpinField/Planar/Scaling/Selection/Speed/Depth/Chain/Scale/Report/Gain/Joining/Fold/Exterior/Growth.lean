module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Deviation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound a finite nonnegative expression uniformly by a monomial on the positive half-line above one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior



def Growth (f : ℝ → ℝ) : Prop :=
  ∃ K ≥ (1:ℝ), ∃ j : ℕ, ∀ t ≥ (1:ℝ), 0 ≤ f t ∧ f t ≤ K*t^j

namespace Growth

variable {f g : ℝ → ℝ}

theorem fixed {C : ℝ} (hc : 0 ≤ C) : Growth (fun _ => C) :=
  ⟨max 1 C,le_max_left ..,0,fun _ _ => ⟨hc,by rw [pow_zero,mul_one]; exact le_max_right ..⟩⟩

theorem self : Growth (fun t => t) :=
  ⟨1,le_rfl,1,fun _ ht => ⟨zero_le_one.trans ht,by rw [pow_one,one_mul]⟩⟩

theorem add (h : Growth f) (e : Growth g) : Growth (fun t => f t + g t) := by
  obtain ⟨K,hK,i,ha⟩ := h
  obtain ⟨L,hL,j,hb⟩ := e
  have hk := zero_le_one.trans hK
  have hl := zero_le_one.trans hL
  refine ⟨K+L,hK.trans (le_add_of_nonneg_right hl),max i j,fun t ht => ?_⟩
  obtain ⟨hp,hq⟩ := ha t ht
  obtain ⟨hr,hs⟩ := hb t ht
  rw [add_mul]
  exact ⟨add_nonneg hp hr,add_le_add
    (hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (le_max_left ..)) hk))
    (hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (le_max_right ..)) hl))⟩

theorem mul (h : Growth f) (e : Growth g) : Growth (fun t => f t * g t) := by
  obtain ⟨K,hK,i,ha⟩ := h
  obtain ⟨L,hL,j,hb⟩ := e
  refine ⟨K*L,one_le_mul_of_one_le_of_one_le hK hL,i+j,fun t ht => ?_⟩
  obtain ⟨hp,hq⟩ := ha t ht
  obtain ⟨hr,hs⟩ := hb t ht
  exact ⟨mul_nonneg hp hr,(mul_le_mul hq hs hr (hp.trans hq)).trans_eq
    (by rw [pow_add]; ring)⟩

theorem pow (h : Growth f) (n : ℕ) : Growth (fun t => f t^n) := by
  obtain ⟨K,hK,i,ha⟩ := h
  refine ⟨K^n,one_le_pow₀ hK,i*n,fun t ht => ?_⟩
  obtain ⟨hp,hq⟩ := ha t ht
  exact ⟨pow_nonneg hp _,(pow_le_pow_left₀ hp hq n).trans_eq (by rw [mul_pow,pow_mul])⟩

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
