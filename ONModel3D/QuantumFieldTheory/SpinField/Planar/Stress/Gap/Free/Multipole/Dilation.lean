module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A convergent radial reading has zero logarithmic derivative limit

The mean value theorem on [r,2r] rules out any nonzero limit of
r times the derivative. This lets the dilation Ward identity pass to
the leading coefficient without differentiating a limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole


variable {u v : ℝ → ℝ} {a b : ℝ}

theorem radial_nonpos (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt u (v r) r)
    (ha : Tendsto u (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun r => r * v r) (𝓝[>] 0) (𝓝 b)) : b ≤ 0 := by
  by_contra! hp
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      HasDerivAt u (v r) r ∧ a-b/8 < u r ∧ u r < a+b/8 ∧ b/2 < r*v r :=
    h.and ((ha.eventually_const_lt (by linarith : a-b/8 < a)).and
      ((ha.eventually_lt_const (by linarith : a < a+b/8)).and
        (hb.eventually_const_lt (half_lt_self hp))))
  obtain ⟨R,hR,hR'⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp he
  let r := R/4
  have hr : 0 < r := by unfold r; positivity
  have hrr : r < 2*r := by linarith
  have hRr : 2*r < R := by unfold r; linarith
  have hseg (s : ℝ) (hs : s ∈ Set.Icc r (2*r)) : HasDerivAt u (v s) s :=
    (hR' ⟨hr.trans_le hs.1,hs.2.trans_lt hRr⟩).1
  obtain ⟨t,ht,hv⟩ := exists_hasDerivAt_eq_slope u v hrr
    (fun s hs => (hseg s hs).continuousAt.continuousWithinAt)
    (fun s hs => hseg s (Set.Ioo_subset_Icc_self hs))
  have h₁ := (hR' ⟨hr,hrr.trans hRr⟩).2.1
  have h₂ := (hR' ⟨hr.trans hrr,hRr⟩).2.2.1
  have h₃ := (hR' ⟨hr.trans ht.1,ht.2.trans hRr⟩).2.2.2
  have h₄ := pos_of_mul_pos_right ((half_pos hp).trans h₃) (hr.trans ht.1).le
  have h₅ := (eq_div_iff (sub_pos.mpr hrr).ne').mp hv
  linarith only [h₁,h₂,h₃,h₅,mul_lt_mul_of_pos_right ht.2 h₄]

theorem radial_zero (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt u (v r) r)
    (ha : Tendsto u (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun r => r * v r) (𝓝[>] 0) (𝓝 b)) : b = 0 := by
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt (-u) (-v r) r := h.mono fun _ hh => hh.neg
  exact le_antisymm (radial_nonpos h ha hb) (neg_nonpos.mp
    (radial_nonpos hn ha.neg (by simpa only [mul_neg] using! hb.neg)))

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
