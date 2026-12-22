module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Terminal

/-! A column bound on an arbitrary subset of the inner annulus.
The second Wick term only uses the comparison within the displaced
terminal cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Threshold Bridge
open Critical (slidingConstant slidingConstant_pos)
open NearLeg (factor factor_pos)

def volumeFactor (L : ℕ) := (2*(L:ℝ)+1)^3
def column (L : ℕ) (d : ℝ) :=
  slidingConstant * (↑(2*L:ℕ):ℝ)^2 + volumeFactor L * (factor / d)

theorem column_pos (L : ℕ) {d : ℝ} (hd : 0 < d) : 0 < column L d := by
  have hp := factor_pos
  have hs := slidingConstant_pos
  unfold column volumeFactor
  positivity

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L R s : ℕ} {d : ℝ}
    {E : Finset Site} {w y : Site}

theorem column_sum (hν : IsFreeBoundaryState betaChi ν)
    (hL : 0 < L) (hR : 0 < R) (hd : 0 < d)
    (ht : d * axial ν s ≤ axial ν (s+(4*L+3)*R)) (hy : y ∈ terminal L R s)
    (hs : E ⊆ ringSites L R) (hw : w ∈ E) :
    ∑ u ∈ E, background ν y u w ≤ column L d * boxSum ν R := by
  have hx := boxDensity_pos hν hR
  have h₀ := mem_ring.mp (hs hw)
  have hb : twoPoint ν w ≤ factor * boxDensity ν R :=
    NearLeg.point_near hν hR (by linarith only [h₀.1,norm_nonneg w])
  have h₁ := axial_pos hν s
  have h₂ := twoPoint_pos hν y
  have h₃ := factor_pos
  have h (u) (hu : u ∈ E) : background ν y u w ≤
      twoPoint ν (w-u) + factor / d * boxDensity ν R := by
    have he : background ν y u w ≤
        twoPoint ν (w-u) + twoPoint ν w * twoPoint ν (y-u) / twoPoint ν y := by
      rw [StatisticalMechanics.free_unique hν free_at_chi]
      exact background_upper betaChi_pos y u w
    refine he.trans (add_le_add le_rfl ?_)
    have ht' := (terminal_bounds hν ht hy (Finset.mem_filter.mp (hs hu)).1).2
    refine (div_le_div₀ (by positivity) (mul_le_mul hb ht' (twoPoint_nonneg hν _)
      (by positivity)) (by positivity) (terminal_lower hν ht hy)).trans_eq ?_
    field_simp
  have hv : (E.card:ℝ) ≤ volumeFactor L * (R:ℝ)^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (ring_volume L hR)
  have hl : ∑ u ∈ E, twoPoint ν (w-u) ≤ boxSum ν (2*L*R) := by
    have he (u : Site) : twoPoint ν (w-u) = twoPoint ν (u-w) := by
      rw [← twoPoint_neg hν (w-u),neg_sub]
    simp_rw [he]
    apply Critical.sum_spinTwoPoint_le (twoPoint_nonneg hν)
    intro u hu
    rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_mul,Nat.cast_two,mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (mem_ring.mp (hs hu)).2 h₀.2)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  refine (add_le_add (hl.trans (NearLeg.box_multiple hν hR
    (by positivity : 0 < 2*L))) (mul_le_mul_of_nonneg_right hv (by positivity))).trans_eq ?_
  unfold boxDensity column
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
