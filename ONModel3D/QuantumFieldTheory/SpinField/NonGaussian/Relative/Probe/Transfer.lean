module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Column
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Deficit

/-! Use the annular mark estimate before choosing the two ordinary probe endpoints. The error stays as a sum of nonnegative Wick deficits until both endpoint sums have been taken. -/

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

theorem away (hν : IsFreeBoundaryState betaChi ν)
    (hg : d * boxDensity ν R ≤ axial ν (3*multiplier L*R))
    (hx : x ∈ box (8*R)) (hz : w ∈ box (L*R)) :
    d * boxDensity ν R ≤ twoPoint ν (x-w) :=
  hg.trans (Charge.twoPoint_axis_le hν ((Charge.Cube.l1_le
    (sub_box (embed_right L hx) hz)).trans_eq (Nat.mul_assoc ..).symm))

theorem inserted (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < R)
    (hd : 0 < d) (hg : d * boxDensity ν R ≤ axial ν (3*multiplier L*R))
    (hx : x ∈ box (8*R)) (hy : y ∈ box (8*R)) (he : E ⊆ ringSites L R)
    (hs : δ * (R:ℝ)^3 ≤ E.card) :
    δ*d^2 * boxSum ν R * boxDensity ν R ≤
      (∑ z ∈ E, background ν y z x) * twoPoint ν y + loss ν (L*R) x y := by
  have hh : E ⊆ box (L*R) := fun _ hz => (Finset.mem_filter.mp (he hz)).1
  have h0 : (0:Site) ∈ box (L*R) := by rw [Critical.mem_box_norm,norm_zero]; positivity
  have h₁ := away hν hg hy h0
  rw [sub_zero] at h₁
  have hp := boxDensity_pos hν hr
  have h₂ (z) (hz : z ∈ E) : (d * boxDensity ν R)^2 ≤
      background ν y z x * twoPoint ν y + Bridge.deficit ν 0 z x y := by
    have hb : background ν y z x * twoPoint ν y = fourPoint ν 0 z x y :=
      div_mul_cancel₀ _ (twoPoint_pos hν y).ne'
    rw [hb,Bridge.deficit,sub_zero,sub_zero,← twoPoint_eq,sq]
    have hm := mul_le_mul h₁ (away hν hg hx (hh hz)) (by positivity) (twoPoint_nonneg hν _)
    linarith only [hm,mul_nonneg (twoPoint_nonneg hν x) (twoPoint_nonneg hν (y-z))]
  have ht := Finset.sum_le_sum h₂
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.sum_mul] at ht
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => Bridge.deficit ν 0 z x y)
    hh (fun _ _ _ => nonneg hν ..)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs (sq_nonneg (d * boxDensity ν R))).trans
    (ht.trans (add_le_add le_rfl hl)))
  exact le_of_eq (by unfold boxDensity; field_simp)

theorem transfer_point (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < R)
    (hd : 0 < d) (hg : d * boxDensity ν R ≤ axial ν (3*multiplier L*R))
    (hx : x ∈ box (8*R)) (hy : y ∈ box (8*R)) (he : E ⊆ ringSites L R)
    (hs : δ * (R:ℝ)^3 ≤ E.card) {t : ℝ} (ht : 0 < t)
    (hsig : ∀ z ∈ E, t ≤ background ν y 0 z) :
    t * (δ*d^2 * boxSum ν R * boxDensity ν R) ≤
      4 * (price L d * boxSum ν R) * fourPoint ν 0 0 x y + t * loss ν (L*R) x y := by
  have hk := price_pos L hd
  have hp := boxSum_pos hν R
  have hy' := twoPoint_pos hν y
  have hb := away hν hg hy (by rw [Critical.mem_box_norm,norm_zero]; positivity : (0:Site) ∈ box (L*R))
  rw [sub_zero] at hb
  have hc := (directed_window hν y x).cancel (background_pos_or_zero hν y) E ht
    (show 0 ≤ price L d * boxSum ν R by positivity) hsig
    (fun w hw => column_bound hν hr he hw hy hd hb)
  refine (mul_le_mul_of_nonneg_left (inserted hν hr hd hg hx hy he hs) ht.le).trans ?_
  rw [mul_add,← mul_assoc]
  refine add_le_add ((mul_le_mul_of_nonneg_right hc hy'.le).trans_eq ?_) le_rfl
  rw [mul_assoc (4 * _),show background ν y 0 x * twoPoint ν y = fourPoint ν 0 0 x y from
    div_mul_cancel₀ _ hy'.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
