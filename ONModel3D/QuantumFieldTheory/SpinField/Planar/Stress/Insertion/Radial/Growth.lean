module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Space

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Uniform radial contraction from boundedness and the exact reflection
identity. An arbitrary real power may be factored out beforehand. -/

private theorem value_control (f : ℝ → ℝ) (hb : ∃ C, ∀ r, 0 < r → r ≤ 1 → f r ≤ C)
    (hs : ∀ r, 0 < r → r ≤ 1 → 2 * f r ≤ f 1 + f (r*r))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : f r ≤ f 1 := by
  obtain ⟨C,hC⟩ := hb
  let A := f '' Set.Ioc 0 1
  have ha : BddAbove A := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hC t ht.1 ht.2
  have hm {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : f t ≤ sSup A :=
    le_csSup ha ⟨t,⟨ht,ht'⟩,rfl⟩
  have hsup : sSup A ≤ (f 1 + sSup A) / 2 := by
    refine csSup_le ⟨f 1,1,⟨one_pos,le_rfl⟩,rfl⟩ ?_
    rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
    have h := hm (mul_pos ht ht) ((mul_le_of_le_one_right ht.le ht').trans ht')
    linarith only [h,hs t ht ht']
  exact (hm hr hr').trans (by linarith)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem growth (u : ℝ → H) (p : ℝ)
    (hb : ∃ C, ∀ r, 0 < r → r ≤ 1 → ‖u r‖^2 ≤ C * r^p)
    (hs : ∀ r, 0 < r → r ≤ 1 → ‖u r‖^2 = ⟪u 1, u (r*r)⟫_ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ‖u r‖^2 ≤ ‖u 1‖^2 * r^p := by
  let f : ℝ → ℝ := fun t => ‖u t‖^2 / t^p
  have hb' : ∃ C, ∀ t, 0 < t → t ≤ 1 → f t ≤ C := by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C,fun t ht ht' => (div_le_iff₀ (Real.rpow_pos_of_pos ht p)).mpr (hC t ht ht')⟩
  have h (t) (ht : 0 < t) (ht' : t ≤ 1) : 2 * f t ≤ f 1 + f (t*t) := by
    have hn := sq_nonneg ‖u 1 - (t^p)⁻¹ • u (t*t)‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, ← hs t ht ht'] at hn
    simp only [f, Real.one_rpow, Real.mul_rpow ht.le ht.le, div_eq_mul_inv, mul_inv]
    linarith only [hn]
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hr p)]
  exact (value_control f hb' h hr hr').trans_eq (by simp [f])

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
