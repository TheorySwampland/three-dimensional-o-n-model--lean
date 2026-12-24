module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Label

/-! Termwise integration of the local error in xy-threshold/separation.md
(8). The same majorant works after adding any fixed number of arrows. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open MeasureTheory StatisticalMechanics.PhaseDiagram XY XY.Current
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem abs_sum {ι : Type} {f g : ι → ℝ} {a b : ℝ} (ha : HasSum f a)
    (hb : HasSum g b) (h : ∀ i, |f i| ≤ g i) : |a| ≤ b :=
  abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hb.neg ha,
    hasSum_le (fun i => (abs_le.mp (h i)).2) ha hb⟩

theorem abs_weakened (ν : ProbabilityMeasure (SpinConfiguration 2))
    (L : Finset LatticeBond) (p : Charge Site) :
    |weakened β ν L p| ≤ ∑' m : Counts L, factor β m := by
  refine abs_sum (remove ν L p) (summable_weight (rate (half β L))).hasSum fun m => ?_
  rw [abs_mul,abs_negative]
  exact mul_le_of_le_one_right (factor_pos _).le (Arm.abs_readCharge_le ν _)

theorem weakened_cluster (hν : IsFreeBoundaryState β ν) (L : Finset LatticeBond) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Counts L) (x y : Site),
      |weakened β ν L (sector L u * (evaluation x / evaluation y)) -
        weakened β ν L (sector L u) * twoPoint ν (y-x)| ≤
          B * major u * twoPoint ν x * twoPoint ν y := by
  obtain ⟨A,ha,he⟩ := sector_cluster hν L
  let c := ∑' m : Counts L, factor β m * major m
  have hc : 0 ≤ c := tsum_nonneg fun m => mul_nonneg (factor_pos _).le (major_pos _).le
  refine ⟨A*c,by positivity,fun u x y => ?_⟩
  have hs := (remove (β := β) ν L (sector L u * (evaluation x / evaluation y))).sub
    ((remove (β := β) ν L (sector L u)).mul_right (twoPoint ν (y-x)))
  have hb := (summable_major (β := β) L).hasSum.mul_right (A * major u * twoPoint ν x * twoPoint ν y)
  refine (abs_sum hs hb ?_).trans_eq (by unfold c; ring)
  intro m
  rw [mul_assoc (Current.weight _ _),← mul_sub,abs_mul,abs_negative,
    mul_right_comm (sector L u) (evaluation x / evaluation y),← sector_add]
  refine (mul_le_mul_of_nonneg_left (he (u+m) x y) (factor_pos _).le).trans_eq ?_
  rw [major_add]
  ring

/-- A bound uniform in the sink. Factoring out the two-point function
before summation makes the restoration valid also on escaping sinks. -/
theorem weakened_bound (hν : IsFreeBoundaryState β ν) (L : Finset LatticeBond) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Counts L) (y : Site),
      |weakened β ν L (sector L u * (evaluation 0 / evaluation y)) / twoPoint ν y| ≤
        C * major u := by
  obtain ⟨B,hB,he⟩ := weakened_cluster hν L
  let c := ∑' m : Counts L, factor β m
  have hc : 0 ≤ c := tsum_nonneg fun m => (factor_pos _).le
  refine ⟨c+B,by positivity,fun u y => ?_⟩
  have hg := twoPoint_pos hν y
  have ht := he u 0 y
  rw [sub_zero,show twoPoint ν 0 = 1 from spinTwoPoint_zero ν,mul_one] at ht
  rw [abs_div,abs_of_pos hg,div_le_iff₀ hg]
  have hv : |weakened β ν L (sector L u)| ≤ c * major u :=
    (abs_weakened _ _ _).trans (le_mul_of_one_le_right hc (major_one _))
  have hm := mul_le_mul_of_nonneg_right hv hg.le
  rw [← abs_of_pos hg,← abs_mul,abs_of_pos hg] at hm
  have hu := (abs_sub_abs_le_abs_sub _ _).trans ht
  linarith only [hu,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
