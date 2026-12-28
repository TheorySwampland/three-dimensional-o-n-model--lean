module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Chart

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Kelvin inversion between two charts centered at the active slot.
In the reflected coordinates this is a rotation and a common translation.
We choose a small enough chart to keep the translation in the ball. -/

open Matrix Stress.Geometry

variable {x p : Point 2} {r Δ : ℝ} {n : ℕ} {y : Config 2 n}

theorem radius_inverted (hp : p ≠ 0) (hx : x ≠ 0) :
    radius (inversion p - inversion x) = radius (p - x) / (radius p * radius x) :=
  UniqueCFT.radius_sub_inversion hp hx

theorem inverted_delta (hx : x ≠ 0) (hp : p ≠ 0) (h : p ≠ x) :
    inversion (inversion p - inversion x) =
      radius x ^ 2 • (reflection x).mulVec (inversion (p-x)) - x := by
  have hx' := (radius_pos hx).ne'
  have hp' := (radius_pos hp).ne'
  have hd := (radius_pos (sub_ne_zero.mpr h)).ne'
  rw [inversion,radius_inverted hp hx,reflection_apply]
  funext i
  simp only [inversion,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,dotProduct_smul,dotProduct_sub]
  field_simp
  simp only [radius_sq,sub_dotProduct,dotProduct_sub,dotProduct_comm p x]
  ring

theorem reflected_word (hx : x ≠ 0) (hp : p ≠ 0) (h : p ≠ x) (hr : 0 < r) :
    inversion ((r*radius x ^ 2) • (inversion p - inversion x)) =
    (reflection x).mulVec (inversion (r • (p-x))) + -(r⁻¹ • inversion x) := by
  have hs := sq_pos_of_pos (radius_pos hx)
  rw [inv_scale (mul_pos hr hs),inverted_delta hx hp h,inv_scale hr,
    mul_inv,← smul_smul,smul_sub,inv_smul_smul₀ hs.ne',smul_sub,
    mulVec_smul,sub_eq_add_neg]
  rfl

theorem scaled_radius (hx : x ≠ 0) (hp : p ≠ 0) (h : p ≠ x) (hr : 0 < r) :
    radius (inversion ((r*radius x ^ 2) • (inversion p - inversion x))) =
      radius p / radius x * radius (inversion (r • (p-x))) := by
  have hs := mul_pos hr (sq_pos_of_pos (radius_pos hx))
  have hu := (radius_pos hx).ne'
  have hv := (radius_pos hp).ne'
  have hw := (radius_pos (sub_ne_zero.mpr h)).ne'
  rw [inv_radius (smul_ne_zero hs.ne' (sub_ne_zero.mpr (inv_injective.ne h))),
    inv_radius (smul_ne_zero hr.ne' (sub_ne_zero.mpr h)),
    radius_smul hs.le,radius_smul hr.le,radius_inverted hp hx]
  field_simp

theorem reflected_size (hx : x ≠ 0) (hy : ∀ i, y i ≠ 0) (hd : ∀ i, y i ≠ x)
    (hr : 0 < r) :
    size Δ (inversion ∘ magnify (r*radius x ^ 2) (inversion x,inversion ∘ y)) =
      (∏ i, radius (y i) ^ (2*Δ)) / (radius x ^ (2*Δ)) ^ n *
        size Δ (inversion ∘ magnify r (x,y)) := by
  have he : (radius x ^ (2*Δ)) ^ n = ∏ _ : Fin n, radius x ^ (2*Δ) := by simp
  rw [size,size,he,← Finset.prod_div_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [magnify,Function.comp_apply,scaled_radius hx (hy i) (hd i) hr]
  rw [Real.mul_rpow (div_nonneg (radius_pos (hy i)).le (radius_pos hx).le)
    (show 0 ≤ radius (inversion (r • (y i - x))) from Real.sqrt_nonneg _),Real.div_rpow (radius_pos (hy i)).le (radius_pos hx).le]

theorem reflected_factor (n : ℕ) (Δ : ℝ) (hx : x ≠ 0) (hr : 0 < r) :
    (r * radius x ^ 2) ^ ((n:ℝ) * Δ + 3) =
      r ^ ((n:ℝ) * Δ + 3) * radius x ^ (2*(3:ℝ)) * (radius x ^ (2*Δ)) ^ n := by
  have hv := radius_pos hx
  have he : radius x ^ 2 = radius x ^ (2:ℝ) := (Real.rpow_two _).symm
  rw [Real.mul_rpow hr.le (by positivity),he,← Real.rpow_mul hv.le,
    ← Real.rpow_mul_natCast hv.le,mul_assoc,← Real.rpow_add hv]
  congr 2
  ring

theorem distant_scale (hy : ∀ i, y i ≠ x) :
    ∀ᶠ r : ℝ in atTop, ∀ i, 3 < radius (magnify r (x,y) i) := by
  refine eventually_all.mpr fun i => ?_
  have hd := radius_pos (sub_ne_zero.mpr (hy i))
  filter_upwards [eventually_gt_atTop (3/radius (y i-x)),eventually_gt_atTop (0:ℝ)]
    with r hr hs
  simp only [magnify,radius_smul hs.le]
  exact (div_lt_iff₀ hd).mp hr

theorem reflected_scale (hx : x ≠ 0) (hd : ∀ i, y i ≠ x) :
    ∃ r : ℝ, 0 < r ∧ ‖-(r⁻¹ • inversion x)‖ < 1/3 ∧
      (∀ i, 3 < radius (magnify r (x,y) i)) ∧
      ∀ i, 3 < radius (magnify (r*radius x^2) (inversion x,inversion ∘ y) i) := by
  have hs := sq_pos_of_pos (radius_pos hx)
  have ht := tendsto_id.atTop_mul_const hs
  have hm := ht.eventually (distant_scale (y := inversion ∘ y) (x := inversion x)
    fun i => inv_injective.ne (hd i))
  obtain ⟨r,⟨hr,hu⟩,ha,hb⟩ := (((eventually_gt_atTop (0:ℝ)).and
    (eventually_gt_atTop (3 * ‖inversion x‖))).and ((distant_scale hd).and hm)).exists
  refine ⟨r,hr,?_,ha,hb⟩
  rw [norm_neg,norm_smul_of_nonneg (inv_pos.mpr hr).le,inv_mul_lt_iff₀ hr]
  linarith only [hu]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
