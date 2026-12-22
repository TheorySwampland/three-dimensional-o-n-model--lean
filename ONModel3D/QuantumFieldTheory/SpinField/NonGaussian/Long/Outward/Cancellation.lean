module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Deficit

/-! Apply the reciprocal weights in the two-visit bound. The two
outer points are reflected at exactly the target axial distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Threshold Bridge Qualification
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)

def transferCost (L : ℕ) (d δ κ : ℝ) := 16 * column L d / (κ*d^2*δ^2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L R s : ℕ}
    {κ d δ a : ℝ} {x y : Site} {E : Finset Site}

theorem terminal_upper (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) (ht : d * axial ν s ≤ axial ν (s+(4*L+3)*R))
    (hx : x ∈ terminal L R s) (hy : y ∈ terminal L R s) :
    background ν y 0 x ≤ 2 * amplitude ν s / d := by
  have hp := amplitude_pos hν s
  have hg := axial_pos hν s
  change fourPoint ν 0 0 x y / twoPoint ν y ≤ _
  exact (div_le_div₀ (by positivity) (terminal_mirror hν hx hy)
    (by positivity) (terminal_lower hν ht hy)).trans_eq (by field_simp)

theorem cancel (hν : IsFreeBoundaryState betaChi ν)
    (hL : 0 < L) (hR : 0 < R) (hs : 0 < s) (hκ : 0 < κ) (hd : 0 < d)
    (hδ : 0 < δ) (ha : 0 < a) (hstart : κ * boxDensity ν R ≤ axial ν R)
    (hg : a * boxDensity ν s ≤ axial ν s) (ht : d * axial ν s ≤ axial ν (s+(4*L+3)*R))
    (hx : x ∈ terminal L R s) (hy : y ∈ terminal L R s)
    (hE : E ⊆ ringSites L R) (he : δ * (R:ℝ)^3 ≤ E.card)
    (hsig : ∀ u ∈ E, δ * amplitude ν R ≤ background ν y 0 u)
    (hloss : (∑ z ∈ E, Bridge.deficit ν 0 z x y) ≤
      ((d*a)^2/2) * E.card * boxDensity ν s ^ 2) :
    amplitude ν R / axial ν R ≤ transferCost L d δ κ * (amplitude ν s / axial ν s) := by
  have hb := Average.background_sum_lower hν hs ha hd hg (terminal_lower hν ht hy)
    (fun z hz => (terminal_bounds hν ht hx (Finset.mem_filter.mp (hE hz)).1).1) hloss
  have hp := amplitude_pos hν R
  have ht' := amplitude_pos hν s
  have hC := column_pos L hd
  have hu := axial_pos hν R
  have hv := axial_pos hν s
  have hX := boxSum_pos hν R
  have hc := (directed_window hν y x).cancel (background_pos_or_zero hν y) E
    (mul_pos hδ hp) (mul_pos hC hX).le hsig
    (fun w hw => column_sum hν hL hR hd ht hy hE hw)
  have hs' : boxSum ν R ≤ axial ν R / κ * (R:ℝ)^3 := by
    rw [boxDensity,← mul_div_assoc,div_le_iff₀ (by positivity)] at hstart
    rwa [div_mul_eq_mul_div,le_div_iff₀' hκ]
  have hmain : δ * amplitude ν R * (d/2 * (δ*(R:ℝ)^3) * axial ν s) ≤
      4 * (column L d * (axial ν R / κ * (R:ℝ)^3)) * (2 * amplitude ν s / d) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hv.le).trans hb)
        (by positivity)) (hc.trans ?_)
    exact mul_le_mul (by gcongr) (terminal_upper hν hd ht hx hy)
      (background_pos_or_zero hν _ _ _) (by positivity)
  unfold transferCost
  apply le_of_mul_le_mul_left _ (show 0 < (d/2 * δ^2 * (R:ℝ)^3 * axial ν s * axial ν R) by positivity)
  convert hmain using 1 <;> field_simp
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
