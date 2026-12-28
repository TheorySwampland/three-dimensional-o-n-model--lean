module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Gram

/-! Stability of the three scalar wall readings under a small
unprojected second-order perturbation. The estimate is independent
of the radius and does not divide the error by the heat norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

def vector (ν : State) (Y : Observable) : Vector ν := ContinuousMap.toLp 2 ν.toMeasure ℝ Y

def predicted (ν : State) (R : ℝ) (Y : Observable) : Vector ν :=
  vector ν ⟨_,continuous_resample betaChi (ball R) Y⟩

theorem predicted_heat (ν : State) (r : ℝ) :
    predicted ν r (Unit.U ν 0) = P ν r 0 := by
  unfold predicted vector P
  exact congrArg (ContinuousMap.toLp 2 ν.toMeasure ℝ)
    (ContinuousMap.ext fun σ => (wall_origin ν _ σ).symm)

variable {ν : State} {n : ℕ} {a B δ : ℝ} {X Y : Observable}
    (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem inner_predicted (R : ℝ) (X Y : Observable) :
    ⟪predicted ν R X,predicted ν R Y⟫_ℝ = copyPair ν R X Y := by
  rw [real_inner_comm,predicted,predicted,vector,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.coe_mk]
  exact (exterior_pair hν (ball R) X ⟨_,continuous_resample betaChi (ball R) Y⟩
    (fun _ _ => resample_fill _ _ _ _ _)).symm

theorem predict_contraction (R : ℝ) (X Y : Observable) :
    ‖predicted ν R X - predicted ν R Y‖ ≤ ‖vector ν X - vector ν Y‖ := by
  let z := predicted ν R X - predicted ν R Y
  have hh (F G : Observable) : ⟪predicted ν R F,predicted ν R G⟫_ℝ =
      ⟪vector ν F,predicted ν R G⟫_ℝ := by
    rw [inner_predicted hν,real_inner_comm,predicted,vector,vector,ContinuousMap.inner_toLp]
    simp only [starRingEnd_apply,star_trivial,copyPair,ContinuousMap.coe_mk]
  have he : ⟪z,z⟫_ℝ = ⟪vector ν X - vector ν Y,z⟫_ℝ := by
    simp only [z,inner_sub_left,inner_sub_right,hh]
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · exact hz.ge.trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hz
  rw [← sq,← real_inner_self_eq_norm_sq,he]
  exact real_inner_le_norm _ _

theorem gram_distance :
    Gram ν a n Y B δ ↔
      ‖predicted ν (width a n) Y‖ ^ 2 ≤ B^2 ∧ ∃ c : ℝ,
        ‖predicted ν (width a n) Y - c • P ν (width a n) 0‖^2 ≤ δ^2 := by
  let x := predicted ν (width a n) Y
  let y := P ν (width a n) 0
  have hp : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (D_pos hν _)
  have hi (c : ℝ) : (‖x - c • y‖^2 - δ^2) * ‖y‖^2 =
      (‖x‖^2 - δ^2) * ‖y‖^2 - ⟪y,x⟫_ℝ^2 + (c * ‖y‖^2 - ⟪y,x⟫_ℝ)^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x y,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    ring
  simp only [Gram,← inner_predicted hν,predicted_heat,real_inner_self_eq_norm_sq]
  refine and_congr_right fun _ => ?_
  change (‖x‖^2 - δ^2) * ‖y‖^2 ≤ ⟪y,x⟫_ℝ^2 ↔ ∃ c : ℝ, ‖x - c • y‖^2 ≤ δ^2
  constructor
  · intro h
    refine ⟨⟪y,x⟫_ℝ/‖y‖^2,sub_nonpos.mp (nonpos_of_mul_nonpos_right ?_ hp)⟩
    rw [mul_comm,hi,div_mul_cancel₀ _ hp.ne',sub_self]
    linarith only [h]
  rintro ⟨c,hc⟩
  have hb := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hp.le
  rw [hi] at hb
  linarith only [hb,sq_nonneg (c * ‖y‖ ^ 2 - ⟪y,x⟫_ℝ)]

theorem predicted_nested {r s : ℝ} (hrs : r ≤ s) (X Y : Observable) :
    ⟪predicted ν r X,predicted ν s Y⟫_ℝ = ⟪predicted ν s X,predicted ν s Y⟫_ℝ := by
  rw [inner_predicted hν,real_inner_comm,predicted,predicted,vector,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.coe_mk]
  exact (exterior_pair hν (ball r) X ⟨_,continuous_resample betaChi (ball s) Y⟩
    (wall_fill_of_subset (ball_mono hrs) _)).symm

theorem predicted_error {r s : ℝ} (hrs : r ≤ s) (X Y : Observable) (c : ℝ) :
    ‖predicted ν s X - c • predicted ν s Y‖ ≤ ‖predicted ν r X - c • predicted ν r Y‖ := by
  let z := fun t => predicted ν t X - c • predicted ν t Y
  have he : ⟪z r,z s⟫_ℝ = ⟪z s,z s⟫_ℝ := by
    simp only [z,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      predicted_nested hν hrs]
  rcases (norm_nonneg (z s)).eq_or_lt with hz | hz
  · exact hz.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_right
    (((sq ‖z s‖).symm.trans (real_inner_self_eq_norm_sq _).symm).trans he.symm |>.trans_le
      (real_inner_le_norm _ _)) hz

/-- Enlarging the resampled region only decreases both errors.
The heat coefficient chosen on the smaller ball may be retained. -/
theorem enlarge {b : ℝ} {m : ℕ} (hrs : width a n ≤ width b m)
    (hg : Gram ν a n X B δ) : Gram ν b m X B δ := by
  rw [gram_distance hν] at hg ⊢
  obtain ⟨hx,c,hc⟩ := hg
  have h := predicted_error hν hrs X (Unit.U ν 0)
  simp only [predicted_heat] at h
  have hz := h 0
  rw [zero_smul,zero_smul,sub_zero,sub_zero] at hz
  exact ⟨(pow_le_pow_left₀ (norm_nonneg _) hz 2).trans hx,
    c,(pow_le_pow_left₀ (norm_nonneg _) (h c) 2).trans hc⟩

theorem stable {ε : ℝ} (_hε : 0 < ε) (hδ : 0 < δ) (hd : δ + δ ≤ ε)
    (hb : 1 + δ + δ ≤ Real.sqrt (1+ε))
    (hc : ‖vector ν Y - vector ν X‖ ≤ δ)
    (hg : Gram ν a n X (Real.sqrt (1+δ)) δ) : Gram ν a n Y (Real.sqrt (1+ε)) ε := by
  obtain ⟨hx,c,hr⟩ := (gram_distance hν).mp hg
  have hu := (predict_contraction hν (width a n) Y X).trans hc
  apply (gram_distance hν).mpr
  rw [Real.sq_sqrt (by positivity)] at hx
  have hx' := le_of_sq_le_sq (hx.trans (by nlinarith : 1+δ ≤ (1+δ)^2)) (by positivity)
  constructor
  · apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_le_norm_sub_add _ (predicted ν (width a n) X)).trans ?_
    exact (add_le_add hu hx').trans (by linarith only [hb])
  refine ⟨c,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  have hr' := le_of_sq_le_sq hr hδ.le
  rw [← dist_eq_norm] at hu hr' ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add hu hr').trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
