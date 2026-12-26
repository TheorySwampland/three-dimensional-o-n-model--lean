module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero.Result

/-! Apply the same four-point estimate twice, first to four arbitrary
windows and then to two repeated windows. In the second estimate the
leading parameter is read on the original pair of first windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical NonGaussian Scaling Scaling.Collision Filter
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

private theorem small_scale (ha : 0 < α) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Spacing, u.val ≤ δ → v.val ≤ δ →
      C * (u.val * v.val)^α ≤ 1/8 := by
  apply uniform_widths
  intro u v hu hv
  have ht := ((hu.mul hv).rpow_const (Or.inr ha.le)).const_mul C
  rw [zero_mul, Real.zero_rpow ha.ne', mul_zero] at ht
  exact ht.eventually_le_const (by norm_num)

theorem Magnetic.fusionBounds (h : Magnetic ν S z μ Δ) (ha : 0 < α)
    (hm : FourBounds μ α) : FusionBounds μ α := by
  intro x y hxy f g hf hg
  obtain ⟨c,C,δ,hc,hC,hδ,hm₁⟩ := hm x y hxy f g hf hg
  obtain ⟨d,D,η,hd,hD,hη,hm₂⟩ := hm x y hxy (fun _ => f 0) (fun _ => g 0)
    (fun _ => hf 0) (fun _ => hg 0)
  obtain ⟨ε,hε,hp⟩ := pairing_bound h hxy (hf 0) (hg 0)
  obtain ⟨σ,hσ,hs⟩ := small_scale ha D
  refine ⟨min c (d/48), max C (2*D), min (min δ η) (min ε σ), lt_min hc (by positivity),
    hC.trans_le (le_max_left ..), lt_min (lt_min hδ hη) (lt_min hε hσ), ?_⟩
  intro u v hu hv
  simp only [le_min_iff] at hu hv
  obtain ⟨hreal,hl,hr⟩ := hm₁ u v hu.1.1 hv.1.1
  obtain ⟨_,hl',hr'⟩ := hm₂ u v hu.1.2 hv.1.2
  obtain ⟨hi,hlo,hhi⟩ := hp u v hu.2.1 hv.2.1
  have hw := ((hf 0).localize x u).window
  have hw' := ((hg 0).localize y v).window
  obtain ⟨hL,hU⟩ := Zero.loss_pair h.regular hw hw' hlo hhi
    (hr'.trans (hs u v hu.2.2 hv.2.2))
  have ht := (Real.rpow_pos_of_pos (mul_pos u.property v.property) α).le
  refine ⟨hreal, (mul_le_mul_of_nonneg_right (min_le_left ..) ht).trans hl,
    hr.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht), hi,
    (by norm_num : (0:ℝ) < 1/2).trans_le hlo, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_right ..) ht).trans (le_trans ?_ hL)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hl' (by norm_num)
  · refine hU.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) ht))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hr' zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
