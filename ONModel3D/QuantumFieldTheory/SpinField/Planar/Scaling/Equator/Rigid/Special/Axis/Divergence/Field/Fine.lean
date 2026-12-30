module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Width

/-! How small a width must be compared with the mirror distance ρ. A bound of
one power of the width by a multiple of ρ is enough for all conditions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Filter Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

/-- The conditions on a width t at the mirror distance ρ. -/
structure Fine (A C R τ δ ρ t : ℝ) : Prop where
  pos : 0 < t
  one : t ≤ 1
  room : t ≤ τ
  power : 4/(ρ/16) * t^δ ≤ τ
  width : t * depth A t ≤ ρ/R
  amount : C * (t^4 * depth A t^24) ≤ ρ

theorem exists_fine {A C R τ δ : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ δ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ t : ℝ, 0 < t →
      t^η ≤ c*ρ → Fine A C R τ δ ρ t := by
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, t * depth A t ≤ t^(1/2:ℝ) ∧ t^4 * depth A t^24 ≤ t^2 := by
    filter_upwards [Response.Coarse.absorb one_pos A 1,
      Response.Coarse.absorb (by norm_num : (0:ℝ) < 4) A 24] with t h₁ h₂
    norm_num only [Real.rpow_ofNat,Real.rpow_one,show (4:ℝ)/2 = 2 by norm_num] at h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨t₀,ht₀,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ha
  have ht₀' : 0 < t₀ := ht₀
  let η := min δ (1/2)
  let m := min (min t₀ τ) 1
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hm : 0 < m := lt_min (lt_min ht₀' hτ) one_pos
  let c := min (min (m^η) (τ/64)) (min R⁻¹ (C+1)⁻¹)
  have hc : 0 < c := by
    refine lt_min (lt_min (Real.rpow_pos_of_pos hm _) (by positivity)) (lt_min (inv_pos.mpr hR) ?_)
    positivity
  refine ⟨η,c,hη,(min_le_right _ _).trans (by norm_num),min_le_left _ _,hc,fun ρ hρ hu t ht h => ?_⟩
  have hcm : c ≤ m^η := (min_le_left _ _).trans (min_le_left _ _)
  have hct : c ≤ τ/64 := (min_le_left _ _).trans (min_le_right _ _)
  have hcR : c ≤ R⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hcC : c ≤ (C+1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have htm : t ≤ m := (Real.rpow_le_rpow_iff ht.le hm.le hη).mp
    (h.trans ((mul_le_of_le_one_right hc.le hu).trans hcm))
  have ht₁ : t ≤ 1 := htm.trans (min_le_right _ _)
  have low (q : ℝ) (hq : η ≤ q) : t^q ≤ t^η := Real.rpow_le_rpow_of_exponent_ge ht ht₁ hq
  obtain ⟨h₁,h₂⟩ := hs ⟨ht,htm.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  refine ⟨ht,ht₁,htm.trans ((min_le_left _ _).trans (min_le_right _ _)),?_,?_,?_⟩
  · have h₃ := ((low δ (min_le_left _ _)).trans h).trans (mul_le_mul_of_nonneg_right hct hρ.le)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h₃]
  · have h₃ := (h₁.trans (low _ (min_le_right _ _))).trans (h.trans (mul_le_mul_of_nonneg_right hcR hρ.le))
    exact h₃.trans_eq (inv_mul_eq_div _ _)
  · have h₃ : t^2 ≤ t^η := by
      have := low 2 ((min_le_right _ _).trans (by norm_num))
      rwa [Real.rpow_ofNat] at this
    have h₄ := (h₂.trans h₃).trans (h.trans (mul_le_mul_of_nonneg_right hcC hρ.le))
    refine (mul_le_mul_of_nonneg_left h₄ hC).trans ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left hρ.le ?_
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    linarith only

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
