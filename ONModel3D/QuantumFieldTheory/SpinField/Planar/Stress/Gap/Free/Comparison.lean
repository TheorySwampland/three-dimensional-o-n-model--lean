module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Maximum

/-!
# Removing isolated singularities in the half-space comparison

Subtract a vanishing multiple of the sum of Newton kernels to place
the comparison strictly below zero at each puncture. On the hemisphere
the quadratic barrier dominates a uniform bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}
variable {S : Finset Space} {M R : ℝ}

theorem potential_trace (hx : x ∉ S) : TraceAt (potential S) x 0 := by
  refine TraceAt.sum S (fun p t => (dist t p)⁻¹) fun p hp => TraceAt.kernel ?_
  exact fun he => hx (he.symm ▸ hp)

theorem Regular.compare_ball (h : Regular S f) (hx : x ∉ S) (hi : y i ≤ x i)
    (hR : 0 < R) (hxr : dist x y ≤ R) (hM : 0 < M)
    (hp : ∀ z ∉ S, z i = y i → f z ≤ 0)
    (hb : ∀ z, dist z y = R → f z ≤ M) :
    f x ≤ M * cap i y R x + R⁻¹ * potential S x := by
  rw [← sub_le_iff_le_add',← sub_nonpos]
  let g := fun z => f z - M * cap i y R z - R⁻¹ * potential S z
  have hu : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  refine maximum (f := g) ?_ ?_ ?_ ?_ ?_ hx hi hxr
  · intro z hz
    exact ((h.cont z hz).sub ((cap_cont i y R).continuousAt.const_mul M)).sub
      ((potential_cont hz).const_mul _)
  · intro z hz
    have hs := (h.small z).sub
      (SmallAt.of_continuous ((cap_cont i y R).continuousAt.const_mul M))
    exact (hs.control hz (inv_pos.mpr hR)).mono fun _ he => sub_nonpos.mpr he
  · intro z hz he
    exact sub_nonpos.mpr ((sub_nonpos.mpr
      ((hp z hz he).trans (mul_nonneg hM.le (cap_face he R)))).trans
        (mul_nonneg hu (potential_nonneg S z)))
  · intro z _ hzi he
    have hv := (hb z he).trans (le_mul_of_one_le_right hM.le (cap_sphere hzi he hR))
    exact sub_nonpos.mpr ((sub_nonpos.mpr hv).trans (mul_nonneg hu (potential_nonneg S z)))
  · intro z hz _ _
    refine ⟨_,?_,((h.trace z hz).sub ((cap_trace i y R z).scale M)).sub
      ((potential_trace hz).scale R⁻¹)⟩
    rw [mul_zero,sub_zero,zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hM
      (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr hR))))

theorem Regular.compare (h : Regular S f) (hx : x ∉ S) (hi : y i ≤ x i)
    (hp : ∀ z ∉ S, z i = y i → f z ≤ 0)
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ z, dist z y = R → f z ≤ M) :
    f x ≤ 0 := by
  obtain ⟨M,hM,hb⟩ := hb
  have ht := ((cap_limit i y x).const_mul M).add
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (potential S x))
  rw [mul_zero,zero_mul,add_zero] at ht
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [hb,eventually_gt_atTop 0,eventually_ge_atTop (dist x y)] with R hR h₁ h₂
  exact h.compare_ball hx hi h₁ h₂ hM hp hR


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
