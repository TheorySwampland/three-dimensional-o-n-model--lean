module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Decay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Compatibility of two angular charts along a vertical seam

Apply the estimate to the difference of the two charts, translated so
that the centre of the real overlap is zero. The exponential multiplier
is holomorphic across the whole rectangle. Its real exponent vanishes
on the vertical sides. The loss on the opposite side is still small
enough to leave the stated exponential gain at half height.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter
open scoped Real

namespace Seam

theorem both {F : ℂ → ℂ} {k A M H w : ℝ}
    (hw : 0 < w) (hH : 0 < H) (hk : 0 < k) (hkw : k*w = π/2)
    (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hd : DifferentiableOn ℂ F {z : ℂ | |z.re| ≤ w ∧ |z.im| ≤ 2*H})
    (hf : ∀ z : ℂ, |z.re| ≤ w → |z.im| ≤ 2*H → ‖F z‖ ≤ Real.exp M)
    (hb : ∀ x : ℝ, |x| ≤ w → ‖F x‖ ≤ Real.exp (-A))
    {b : ℝ} (hh : |b| ≤ H) :
    ‖F ((b:ℂ)*Complex.I)‖ ≤ Real.exp (M - A * (Real.exp (-(k*H)) - Real.exp (-(k*(2*H))))) := by
  rcases le_total 0 b with h | h
  · exact rectangle hw hH hk hkw ha hm hd hf hb h (abs_le.mp hh).2
  have hd' : DifferentiableOn ℂ (fun z => F (-z)) {z : ℂ | |z.re| ≤ w ∧ |z.im| ≤ 2*H} := by
    refine hd.comp differentiable_id.neg.differentiableOn ?_
    intro z hz
    simpa only [id_eq, Set.mem_ofPred_eq, Complex.neg_re, Complex.neg_im, abs_neg] using hz
  have hf' (z : ℂ) (hr : |z.re| ≤ w) (hi : |z.im| ≤ 2*H) : ‖F (-z)‖ ≤ Real.exp M :=
    hf (-z) (by simpa only [Complex.neg_re, abs_neg] using hr)
      (by simpa only [Complex.neg_im, abs_neg] using hi)
  have hb' (x : ℝ) (hx : |x| ≤ w) : ‖F (-(x:ℂ))‖ ≤ Real.exp (-A) := by
    simpa only [Complex.ofReal_neg] using hb (-x) (by rwa [abs_neg])
  have he := rectangle hw hH hk hkw ha hm hd' hf' hb' (neg_nonneg.mpr h)
    (by linarith only [(abs_le.mp hh).1])
  simpa only [Complex.ofReal_neg, neg_mul, neg_neg] using he

end Seam

theorem seam (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, Real.exp (N^200) ≤ R →
      ∀ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | |z.re| ≤ (N^121)⁻¹ ∧ |z.im| ≤ 4*N^16} →
      (∀ z : ℂ, |z.re| ≤ (N^121)⁻¹ → |z.im| ≤ 4*N^16 → ‖F z‖ ≤ Real.exp (C*N^17)) →
      (∀ x : ℝ, |x| ≤ (N^121)⁻¹ → ‖F x‖ ≤ Real.exp (-(R^(3/10:ℝ)))) →
      ∀ b : ℝ, |b| ≤ 2*N^16 → ‖F ((b:ℂ)*Complex.I)‖ ≤ Real.exp (-(R^(1/5:ℝ))) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (5*C),
    eventually_ge_atTop (10*(π+4))] with N hn hc hp
  intro R hr F hd hf hb b hh
  have hn' : 0 < N := lt_of_lt_of_le zero_lt_one hn
  have hr' := (Real.exp_pos _).trans_le hr
  let k := (π/2)*N^121
  have hkw : k * (N^121)⁻¹ = π/2 := by unfold k; field_simp
  have hkh : k * (2*N^16) = π*N^137 := by unfold k; ring
  have he : 4*N^16 = 2*(2*N^16) := by ring
  rw [he] at hd hf
  have h := Seam.both (by positivity) (by positivity) (by unfold k; positivity) hkw
    (by positivity) (by positivity) hd hf hb hh
  rw [show k * (2*(2*N^16)) = 2 * (k * (2*N^16)) by ring, hkh] at h
  exact h.trans (Real.exp_le_exp.mpr (Seam.decay hn hc hp hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
