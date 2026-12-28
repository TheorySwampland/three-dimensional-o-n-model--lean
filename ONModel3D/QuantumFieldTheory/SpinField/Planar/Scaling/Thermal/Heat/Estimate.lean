module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Cross

/-! A bound on the initial two-leg response from the Wick cross-terms.
Each cross-pair pays one copy of the two-point profile at the outer
radius. Division by the actual mean of the outer dipole leaves one
such factor. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Infrared (Dipole Cubic)
open Reheat (kernel profile)
open scoped Topology

variable {G : ℝ → ℝ} {P : FieldLaw 2} {H A : Dipole} {r s : Spacing}

theorem Separated.reverse (ha : Separated A) (hg : Relative G) :
    ∃ K > (0 : ℝ), ∀ y > (0 : ℝ), ∀ (H : Dipole) (u : Shape), u ∈ Kernel.region H A →
      G y ≤ K * G (y * separation u) := by
  let d (z : Kernel.Position) := radius (z.1 - z.2)
  have hc : Continuous d := radius_continuous.comp (continuous_fst.sub continuous_snd)
  have hk := IsCompact.prod ha.first ha.second
  obtain ⟨B,hB⟩ := (hk.image hc).bddAbove
  obtain ⟨K,hK,hk'⟩ := hg.compare (inv_pos.mpr (show 0 < |B| + 1 by positivity))
  refine ⟨K,hK,fun y hy H u hu => ?_⟩
  have hp : 0 < separation u := radius_pos (sub_ne_zero.mpr (fun he =>
    Set.disjoint_left.mp ha.apart hu.2.1 (he.symm ▸ hu.2.2)))
  have he : separation u ≤ |B| + 1 :=
    (hB (Set.mem_image_of_mem d hu.2)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hw := hk' (y * separation u) (separation u)⁻¹ (mul_pos hy hp)
    (by simpa only [one_div] using one_div_le_one_div_of_le hp he)
  rw [mul_inv_cancel_right₀ hp.ne'] at hw
  exact hw

namespace Kernel

theorem bridge_bound (hg : Relative (profile P))
    (hrad : ∀ x : Point 2, x ≠ 0 → kernel P x = profile P (radius x)) :
    ∃ K > (0 : ℝ), ∀ r s : Spacing, r.val ≤ s.val →
      ∀ x y : Point 2, ‖x‖ ≤ 1/16 → 1 ≤ ‖y‖ →
        0 ≤ bridge P r s x y ∧ bridge P r s x y ≤ K * profile P s.val := by
  obtain ⟨K,hK,hc⟩ := hg.compare (by norm_num : (0:ℝ) < 1/2)
  refine ⟨K,hK,fun r s hrs x y hx hy => ?_⟩
  let w := r.val • x - s.val • y
  have hs : 0 < s.val := s.property
  have h₁ : ‖r.val • x‖ ≤ s.val / 16 := by
    rw [norm_smul, Real.norm_of_nonneg r.property.le, ← mul_one_div]
    exact mul_le_mul hrs hx (norm_nonneg _) hs.le
  have h₂ : s.val ≤ ‖s.val • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact le_mul_of_one_le_right hs.le hy
  have hw : s.val / 2 ≤ ‖w‖ := by
    have ht := norm_le_norm_sub_add (s.val • y) (r.val • x)
    rw [norm_sub_rev] at ht
    unfold w
    linarith only [ht,h₁,h₂,hs]
  have he := hw.trans (norm_le_radius w)
  have hn := norm_pos_iff.mp ((half_pos hs).trans_le hw)
  change 0 ≤ kernel P w ∧ kernel P w ≤ K * profile P s.val
  rw [hrad _ hn]
  refine ⟨(hg.positive _ (radius_pos hn)).le, ?_⟩
  have hm := hc s.val (radius w / s.val) hs ((le_div_iff₀' hs).mpr (by linarith))
  rwa [mul_div_cancel₀ _ hs.ne'] at hm

/-- The estimate is uniform over all larger outer radii. -/
theorem normalized_bound (hg : Relative (profile P))
    (hrad : ∀ x : Point 2, x ≠ 0 → kernel P x = profile P (radius x))
    (hH : H.Inside) (hA : A.Outside) (ha : Separated A) :
    ∃ C > (0 : ℝ), ∀ r s : Spacing, r.val ≤ s.val →
      ∀ u ∈ region H A, (let f := bridge P r s
        0 ≤ connected P r s u ∧ connected P r s u ≤
        (f u.1.1 u.2.1 * f u.1.2 u.2.2 + f u.1.1 u.2.2 * f u.1.2 u.2.1) / 2) →
      |normalized P r s u| ≤ C * profile P s.val := by
  obtain ⟨K,hK,hb⟩ := bridge_bound hg hrad
  obtain ⟨D,hD,hd⟩ := ha.reverse hg
  refine ⟨K^2 * D, by positivity, fun r s hrs u hu hw => ?_⟩
  have h₁ := inner_norm _ (fun x hx => (hH x hx).1) hu.1.1
  have h₂ := inner_norm _ (fun x hx => (hH x hx).2) hu.1.2
  have h₃ := outer_norm _ (fun x hx => (hA x hx).1) hu.2.1
  have h₄ := outer_norm _ (fun x hx => (hA x hx).2) hu.2.2
  have hG := hg.positive _ s.property
  have hp := ha.positive hg s hu
  have hb' := hb r s hrs
  have he : connected P r s u ≤ K * profile P s.val * (K * profile P s.val) := by
    refine hw.2.trans ?_
    exact (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul (hb' _ _ h₁ h₃).2 (hb' _ _ h₂ h₄).2 (hb' _ _ h₂ h₄).1 (by positivity))
      (mul_le_mul (hb' _ _ h₁ h₄).2 (hb' _ _ h₂ h₃).2 (hb' _ _ h₂ h₃).1 (by positivity)))
      zero_le_two).trans_eq (by ring)
  rw [normalized, abs_div, abs_of_nonneg hw.1, abs_of_pos hp, div_le_iff₀ hp]
  refine he.trans ?_
  have ht := mul_le_mul_of_nonneg_left (hd _ s.property H u hu)
    (by positivity : 0 ≤ K ^ 2 * profile P s.val)
  linarith only [ht]

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
