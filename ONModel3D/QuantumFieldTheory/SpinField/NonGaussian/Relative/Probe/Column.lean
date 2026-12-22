module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Result

/-! Column cost for the annular two-visit estimate when the target cell may meet the annulus. Sum the translated two-point function before applying the box bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Threshold Bridge Qualification Long.Outward
open Critical (Spacing slidingConstant slidingConstant_pos)
open NearLeg (width width_pos factor factor_pos)
open StatisticalMechanics (free_unique)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {i R L : ℕ} {x y w : Site} {δ d κ ρ C : ℝ} {E S T U V : Finset Site}

def multiplier (L : ℕ) := 2 * (L+8)

theorem multiplier_pos (L : ℕ) : 0 < multiplier L := by unfold multiplier; omega

def price (L : ℕ) (d : ℝ) :=
  (1 + factor/d) * (slidingConstant * (multiplier L:ℝ)^2)

theorem price_pos (L : ℕ) (hd : 0 < d) : 0 < price L d := by
  have hp := factor_pos
  have hs := slidingConstant_pos
  have hm := multiplier_pos L
  unfold price
  positivity

theorem sub_box (hx : x ∈ box ((L+8)*R)) (hy : y ∈ box (L*R)) :
    x-y ∈ box (multiplier L*R) := by
  have he := Nat.mul_le_mul_right R (show L ≤ L+8 by omega)
  rw [Critical.mem_box_norm,multiplier,Nat.mul_assoc,Nat.cast_mul,Nat.cast_two,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hx)
    ((Critical.mem_box_norm.mp hy).trans (Nat.cast_le.mpr he)))

theorem embed_left (hx : x ∈ box (L*R)) : x ∈ box ((L+8)*R) :=
  Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hx).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right R (by omega))))

theorem embed_right (L : ℕ) (hx : x ∈ box (8*R)) : x ∈ box ((L+8)*R) :=
  Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hx).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right R (by omega))))

theorem column_aux (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < R)
    (he : E ⊆ ringSites L R) (hx : x ∈ box ((L+8)*R)) :
    ∑ z ∈ E, twoPoint ν (x-z) ≤ slidingConstant * (multiplier L:ℝ)^2 * boxSum ν R := by
  have ht (z : Site) : twoPoint ν (x-z) = twoPoint ν (z-x) := by
    rw [← twoPoint_neg hν (x-z),neg_sub]
  simp_rw [ht]
  refine le_trans ?_ (NearLeg.box_multiple hν hr (multiplier_pos L))
  apply Critical.sum_spinTwoPoint_le (twoPoint_nonneg hν)
  intro z hz
  rw [Critical.mem_box_norm,← norm_neg,neg_sub]
  exact Critical.mem_box_norm.mp (sub_box hx (Finset.mem_filter.mp (he hz)).1)

theorem column_bound (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < R)
    (he : E ⊆ ringSites L R) (hw : w ∈ E) (hy : y ∈ box (8*R))
    (hd : 0 < d) (hg : d * boxDensity ν R ≤ twoPoint ν y) :
    ∑ z ∈ E, background ν y z w ≤ price L d * boxSum ν R := by
  have hh := mem_ring.mp (he hw)
  have hp := factor_pos
  have hb := boxDensity_pos hν hr
  have hw' := NearLeg.point_near hν hr (z := w) (by linarith only [hh.1,norm_nonneg w])
  have hm : twoPoint ν w / twoPoint ν y ≤ factor / d := by
    refine (div_le_div₀ (by positivity) hw' (by positivity) hg).trans_eq ?_
    field_simp
  have ht (z : Site) : background ν y z w ≤ twoPoint ν (w-z) + (factor/d)*twoPoint ν (y-z) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (twoPoint_nonneg hν _)))
    rw [div_mul_eq_mul_div,free_unique hν free_at_chi]
    exact background_upper betaChi_pos y z w
  refine (Finset.sum_le_sum (fun z _ => ht z)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,price,mul_assoc,add_mul,one_mul]
  exact add_le_add (column_aux hν hr he (embed_left (Finset.mem_filter.mp (he hw)).1))
    (mul_le_mul_of_nonneg_left (column_aux hν hr he (embed_right L hy)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
