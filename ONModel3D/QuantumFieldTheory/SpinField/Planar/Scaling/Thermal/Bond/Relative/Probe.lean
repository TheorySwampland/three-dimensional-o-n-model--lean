module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Step

/-! Comparison of the late probe variance with the original axis.
Each increasing sequence has a further positive finite ratio limit.
The constants also cover the initial segment of the positive unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}

theorem Recovers.b_comparable (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, axial ν n ≤ C * b ν S f n ^ 2 ∧
      b ν S f n ^ 2 ≤ C * axial ν n := by
  let X (n : ℕ) := axial ν n / b ν S f n ^ 2
  let Y (n : ℕ) := max (X n) (X n)⁻¹
  have hp (n) : 0 < X n := div_pos (axial_pos hν n) (sq_pos_of_pos (b_pos ν S f n))
  suffices he : ∃ C, ∀ n, Y n ≤ C by
    obtain ⟨C,hC⟩ := he
    refine ⟨C,(hp 0).trans_le ((le_max_left ..).trans (hC 0)),fun n => ?_⟩
    obtain ⟨hl,hu⟩ := max_le_iff.mp (hC n)
    simp only [X,inv_div] at hu
    exact ⟨(div_le_iff₀ (sq_pos_of_pos (b_pos ν S f n))).mp hl,
      (div_le_iff₀ (axial_pos hν n)).mp hu⟩
  by_contra! hn
  choose v hv using fun i : ℕ => hn (i : ℝ)
  have ht : Tendsto (Y ∘ v) atTop atTop :=
    tendsto_atTop_mono (fun i => (hv i).le) tendsto_natCast_atTop_atTop
  have hw : Tendsto v atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨K,hK⟩ := ((Set.finite_Iic N).image Y).bddAbove
    filter_upwards [ht.eventually_gt_atTop K] with i hi
    exact le_of_not_gt fun hh => hi.not_ge (hK ⟨v i,hh.le,rfl⟩)
  obtain ⟨k,_,_,_,c,hk,_,_,_,_,hc,hc',_⟩ := h.doublings hν hf hw
  have hl : Tendsto ((Y ∘ v) ∘ k) atTop (𝓝 (max c c⁻¹)) :=
    hc'.max (hc'.inv₀ hc.ne')
  exact not_tendsto_nhds_of_tendsto_atTop (ht.comp hk.tendsto_atTop) _ hl

/-- All powers of the ratio can be changed to probe units with the
same constant at every radius. -/
theorem Recovers.b_ratio (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R, (axial ν r / axial ν R) ≤
      C * (b ν S f r / b ν S f R)^2 := by
  obtain ⟨C,hC,hb⟩ := h.b_comparable hν hf
  refine ⟨C^2,sq_pos_of_pos hC,fun r R => ?_⟩
  rw [div_pow,← mul_div_assoc, div_le_div_iff₀ (axial_pos hν R) (sq_pos_of_pos (b_pos ν S f R))]
  exact (mul_le_mul (hb r).1 (hb R).2 (sq_nonneg _) (mul_nonneg hC.le (sq_nonneg _))).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
