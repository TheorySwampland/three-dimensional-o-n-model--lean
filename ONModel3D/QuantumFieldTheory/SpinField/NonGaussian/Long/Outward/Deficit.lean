module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Column

/-! Spend the Wick deficit on the full inner box before selecting
the subset that depends on the background endpoint. Only the
eventual threshold depends on the fixed multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open Filter MeasureTheory Threshold
open Critical (Spacing slidingConstant slidingConstant_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {L R N J : ℕ} {δ ε : ℝ}

theorem density_multiple (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < R) (hj : R ≤ J) : boxDensity ν J ≤ slidingConstant * boxDensity ν R := by
  have hx := boxSum_pos hν R
  have hp := slidingConstant_pos
  rw [boxDensity,boxDensity,pow_succ _ 2,pow_succ _ 2,← div_div,← div_div,← mul_div_assoc]
  exact div_le_div₀ (by positivity) (boxSum_scale hν hr hj) (by positivity) (Nat.cast_le.mpr hj)

theorem volume_upper (L : ℕ) (hR : 0 < R) :
    ((box (L*R)).card:ℝ) ≤ volumeFactor L * (R:ℝ)^3 := by
  rw [box_card,volumeFactor,← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (show 2*(L*R)+1 ≤ (2*L+1)*R by
    rw [add_mul,one_mul,mul_assoc]; omega) 3

theorem deficit_pair (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hL : 0 < L) (hN : 0 < N) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ x ∈ terminal L R (N*R), ∃ y ∈ terminal L R (N*R),
      ∀ E ⊆ ringSites L R, δ * (R:ℝ)^3 ≤ E.card →
        (∑ z ∈ E, Bridge.deficit ν 0 z x y) ≤ ε * E.card * boxDensity ν (N*R)^2 := by
  let J := N + L + 1
  have hj : 0 < J := by unfold J; omega
  have hn (o z x y : Site) : 0 ≤ Bridge.deficit ν o z x y := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact Bridge.deficit_nonneg betaChi_pos.le o z x y
  have hp := slidingConstant_pos
  have hv : 0 < volumeFactor L := by unfold volumeFactor; positivity
  let e := ε * δ / (volumeFactor L * slidingConstant^2)
  have hep : 0 < e := by unfold e; positivity
  have ht := Average.eventually_small hn (Average.deficit_shift hν) (boxSum_pos hν)
    (Charge.boxDeficit_three hν hF hW) 0 (by positivity : (0:ℝ) < 1/(J:ℝ)^3)
      (by positivity : (0:ℝ) < 1/(J:ℝ)^3) hep
  have hu : Tendsto (fun R : ℕ => J*R) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hj) tendsto_id
  filter_upwards [hu.eventually ht,eventually_gt_atTop 0] with R hh hr
  have sub : box (L*R) ⊆ box (2*(J*R)) := by
    intro u hu'
    rw [Critical.mem_box_norm] at hu' ⊢
    have hle : L*R ≤ J*R := Nat.mul_le_mul_right _ (by unfold J; omega)
    exact hu'.trans (Nat.cast_le.mpr (by omega))
  have sub' : terminal L R (N*R) ⊆ box (2*(J*R)) := by
    intro u hu'
    have hle : N*R+L*R+R = J*R := by unfold J; ring
    exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp
      (terminal_box L R (N*R) hu')).trans (Nat.cast_le.mpr (by omega)))
  have heq : 1/(J:ℝ)^3 * (↑(J*R:ℕ):ℝ)^3 = (R:ℝ)^3 := by
    rw [Nat.cast_mul,mul_pow]
    field_simp
  obtain ⟨x,hx,y,hy,h⟩ := hh (J*R) (Nat.mul_pos hj hr) le_rfl (by simp)
    (box (L*R)) (terminal L R (N*R)) sub sub' (by
      rw [heq,box_card]
      exact_mod_cast Nat.pow_le_pow_left (by have := Nat.le_mul_of_pos_left R hL; omega) 3)
    (by rw [heq,terminal_card,Nat.cast_pow])
  refine ⟨x,hx,y,hy,fun E hE he' => ?_⟩
  have hle : E ⊆ box (L*R) := fun _ hz => (Finset.mem_filter.mp (hE hz)).1
  have hden := density_multiple hν (Nat.mul_pos hN hr)
    (Nat.mul_le_mul_right R (show N ≤ J by unfold J; omega))
  have hg := boxDensity_pos hν (Nat.mul_pos hj hr)
  have hm := boxDensity_pos hν (Nat.mul_pos hN hr)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ => hn ..)).trans (h.trans ?_)
  change e * ((box (L*R)).card:ℝ) * boxDensity ν (J*R)^2 ≤ _
  calc
    _ ≤ e * (volumeFactor L * (R:ℝ)^3) * (slidingConstant * boxDensity ν (N*R))^2 := by
      gcongr
      exact volume_upper L hr
    _ = ε * (δ * (R:ℝ)^3) * boxDensity ν (N*R)^2 := by unfold e; field_simp
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
