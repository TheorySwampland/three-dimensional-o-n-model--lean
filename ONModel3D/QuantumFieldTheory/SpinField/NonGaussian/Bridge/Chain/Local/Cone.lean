module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Doubling
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Radial

/-! A narrow double cone around the first axis carries a fixed part of the arms in every small ball. Finitely many rotations of the cone cover all directions, and the readings of the rotated legs are comparable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open Harmonic.Magnetic (preserving axis length length_pos)
open scoped ENNReal Topology

variable {F : Field} {t r κ : ℝ} {K : Set (Point 2)} {Q : Matrix (Fin 3) (Fin 3) ℝ} {y : Point 2}

theorem turn_norm (hQ : Q.transpose*Q = 1) (y : Point 2) : ‖Q.mulVec y‖ ≤ 3*‖y‖ := by
  have he : ∑ i, (Q.mulVec y i)^2 = ∑ i, (y i)^2 := by
    have h₁ : Q.mulVec y ⬝ᵥ Q.mulVec y = y ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,← Matrix.dotProduct_mulVec,hQ,Matrix.one_mulVec]
    simpa only [dotProduct,← sq] using h₁
  have hs : ∑ i, (y i)^2 ≤ 3*‖y‖^2 := by
    refine (Finset.sum_le_sum fun i _ => sq_le_sq' (by
      linarith only [neg_abs_le (y i),norm_le_pi_norm y i,Real.norm_eq_abs (y i)])
        ((le_abs_self _).trans (norm_le_pi_norm y i))).trans_eq ?_
    simp
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h₁ := (Finset.single_le_sum (f := fun i => (Q.mulVec y i)^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (he.le.trans hs)
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  linarith only [h₁,sq_nonneg ‖y‖,mul_pow 3 ‖y‖ 2]

/-- The open double cone of slope κ around the first axis. -/
def slim (κ : ℝ) : Set (Point 2) := {y | |y 1| < κ*|y 0| ∧ |y 2| < κ*|y 0|}

theorem slim_open (κ : ℝ) : IsOpen (slim κ) :=
  (isOpen_lt (continuous_apply 1).abs (continuous_const.mul (continuous_apply 0).abs)).inter
    (isOpen_lt (continuous_apply 2).abs (continuous_const.mul (continuous_apply 0).abs))

theorem slim_scale {c : ℝ} (hc : c ≠ 0) : c • y ∈ slim κ ↔ y ∈ slim κ := by
  have hp : 0 < |c| := abs_pos.mpr hc
  simp only [slim,mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,abs_mul,mul_left_comm κ,mul_lt_mul_iff_right₀ hp]

/-- Finitely many rotations carry every direction into the cone. -/
theorem slim_cover (hκ : 0 < κ) : ∃ T : Finset (Matrix (Fin 3) (Fin 3) ℝ), (∀ Q ∈ T, Q.transpose*Q = 1) ∧
    ∀ y : Point 2, y ≠ 0 → ∃ Q ∈ T, Q.mulVec y ∈ slim κ := by
  obtain ⟨T,hT⟩ := (isCompact_sphere (0:Point 2) 1).elim_finite_subcover
    (fun Q : {Q : Matrix (Fin 3) (Fin 3) ℝ // Q.transpose*Q = 1} => {y | Q.val.mulVec y ∈ slim κ})
    (fun Q => (slim_open κ).preimage (by fun_prop : Continuous fun y : Point 2 => Q.val.mulVec y)) fun y hy => by
      have hn : y ≠ 0 := fun h => by simp [h] at hy
      obtain ⟨Q,hQ,he⟩ := axis y
      refine mem_iUnion.mpr ⟨⟨Q,hQ⟩,?_⟩
      have hp := mul_pos hκ (length_pos hn)
      simp [slim,he,Harmonic.Pair.axisPoint,abs_of_pos (length_pos hn),hp]
  classical
  refine ⟨T.image Subtype.val,fun Q hQ => ?_,fun y hy => ?_⟩
  · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hQ
    exact q.2
  · have hp := norm_pos_iff.mpr hy
    have hs : ‖y‖⁻¹ • y ∈ sphere (0:Point 2) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp.ne']
    obtain ⟨Q,hQ,hh⟩ := mem_iUnion₂.mp (hT hs)
    refine ⟨Q.val,Finset.mem_image_of_mem _ hQ,?_⟩
    change Q.val.mulVec (‖y‖⁻¹ • y) ∈ slim κ at hh
    rwa [Matrix.mulVec_smul,slim_scale (inv_ne_zero hp.ne')] at hh

/-- The cone carries a fixed part of the arms. -/
theorem Frame.slim_mass (S : Frame F K t) (hκ : 0 < κ) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ r : ℝ, r ≤ δ →
    armBall F K t r ≤ ENNReal.ofReal C*∫⁻ y in closedBall 0 (3*r) ∩ slim κ,
      ENNReal.ofReal (F.w (tower K t (1/2)) 0 y) := by
  have h := S.law
  have ht := h.pos
  have half : (1/2:ℝ) ≤ 1 := by norm_num
  let B := tower K t 1
  let b := tower K t (1/2)
  have hB : Leg (3*t) B := tower_leg S.compact S.inhabited S.clear ht le_rfl
  have hb : Leg t b := S.leg half
  obtain ⟨T,hT,hc⟩ := slim_cover hκ
  have flip {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose*Q = 1) : Q.transpose.transpose*Q.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hQ
  have hleg {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose*Q = 1) : Leg t fun q => B (Q.transpose.mulVec q) := by
    have hq := flip hQ
    let e := (ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv Q.transpose hq).toHomeomorph
    refine ⟨hB.continuous.comp e.continuous,fun q => hB.nonneg (Q.transpose.mulVec q),hB.compact.comp_homeomorph e,fun q hq' => ?_⟩
    have h₁ := hB.clear _ hq'
    have h₂ := turn_norm hq q
    linarith only [h₁,h₂]
  have hcomp : ∀ Q ∈ T, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ y, y ≠ 0 → ‖y‖ ≤ δ →
      F.w (fun q => B (Q.transpose.mulVec q)) 0 y ≤ C*F.w b 0 y := fun Q hQ =>
    S.near.compare _ _ (hleg (hT Q hQ)) hb S.full
  choose! C δ hC hδ hh using hcomp
  obtain ⟨δ₀,hδ₀,hδ₁⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ Q ∈ T, δ₀ ≤ δ Q := by
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨1,one_pos,fun _ h => absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨Q,hQ,hm⟩ := T.exists_min_image δ hn
      exact ⟨δ Q,hδ Q hQ,hm⟩
  refine ⟨∑ Q ∈ T, C Q,min (δ₀/3) (t/4),Finset.sum_nonneg hC,by positivity,fun r hr => ?_⟩
  have r₁ := hr.trans (min_le_left ..)
  have r₂ := hr.trans (min_le_right ..)
  let f : Point 2 → ℝ≥0∞ := fun y => ENNReal.ofReal (F.w B 0 y)
  let g : Point 2 → ℝ≥0∞ := (closedBall 0 (3*r) ∩ slim κ).indicator fun y => ENNReal.ofReal (F.w b 0 y)
  have hS : MeasurableSet (closedBall (0:Point 2) (3*r) ∩ slim κ) :=
    measurableSet_closedBall.inter (slim_open κ).measurableSet
  have hmB : Measurable f := ((h.measurable_w B (S.leg le_rfl)).comp
    (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hae : ∀ᵐ y : Point 2, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have part (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ T) :
      ∫⁻ y, (closedBall 0 r ∩ {y | Q.mulVec y ∈ slim κ}).indicator f y ≤ ENNReal.ofReal (C Q)*∫⁻ y, g y := by
    have hq := flip (hT Q hQ)
    have hp := preserving hq
    let e := (ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv Q.transpose hq).toHomeomorph
    have he (y : Point 2) : e y = Q.transpose.mulVec y := rfl
    have hinv (y : Point 2) : Q.mulVec (Q.transpose.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp (hT Q hQ),Matrix.one_mulVec]
    rw [← hp.lintegral_comp_emb e.measurableEmbedding,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hae.mono fun y hy => ?_)
    change indicator _ f (Q.transpose.mulVec y) ≤ _
    by_cases hm : Q.transpose.mulVec y ∈ closedBall (0:Point 2) r ∩ {y | Q.mulVec y ∈ slim κ}
    · have h₁ := mem_closedBall_zero_iff.mp hm.1
      have h₂ : y ∈ slim κ := by have := hm.2; rwa [mem_ofPred_eq,hinv] at this
      have h₃ : ‖y‖ ≤ 3*r := by
        have := turn_norm (hT Q hQ) (Q.transpose.mulVec y)
        rw [hinv] at this
        linarith only [this,h₁]
      have h₄ : y ∈ closedBall (0:Point 2) (3*r) ∩ slim κ := ⟨mem_closedBall_zero_iff.mpr h₃,h₂⟩
      rw [indicator_of_mem hm,show g y = ENNReal.ofReal (F.w b 0 y) from indicator_of_mem h₄ _,
        ← ENNReal.ofReal_mul (hC Q hQ)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← S.near.rotate B Q.transpose hq (S.leg le_rfl) (hleg (hT Q hQ)) y (by linarith only [h₃,r₂,ht])
        (by linarith only [h₁,r₂,ht])]
      exact hh Q hQ y hy (by linarith only [h₃,r₁,hδ₁ Q hQ])
    · rw [indicator_of_notMem hm]; exact zero_le
  calc _ = ∫⁻ y, (closedBall 0 r).indicator f y := (lintegral_indicator measurableSet_closedBall _).symm
    _ ≤ ∫⁻ y, ∑ Q ∈ T, (closedBall 0 r ∩ {y | Q.mulVec y ∈ slim κ}).indicator f y := by
      refine lintegral_mono_ae (hae.mono fun y hy => ?_)
      by_cases hm : y ∈ closedBall (0:Point 2) r
      · obtain ⟨Q,hQ,hq⟩ := hc y hy
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun Q => (closedBall 0 r ∩
          {y | Q.mulVec y ∈ slim κ}).indicator f y) (fun _ _ => zero_le) hQ)
        rw [indicator_of_mem hm,indicator_of_mem (⟨hm,hq⟩ : y ∈ closedBall 0 r ∩ {y | Q.mulVec y ∈ slim κ})]
      · rw [indicator_of_notMem hm]; exact zero_le
    _ = ∑ Q ∈ T, ∫⁻ y, (closedBall 0 r ∩ {y | Q.mulVec y ∈ slim κ}).indicator f y :=
      lintegral_finsetSum _ fun Q _ => hmB.indicator (measurableSet_closedBall.inter
        ((slim_open κ).preimage (by fun_prop : Continuous fun y : Point 2 => Q.mulVec y)).measurableSet)
    _ ≤ ∑ Q ∈ T, ENNReal.ofReal (C Q)*∫⁻ y, g y := Finset.sum_le_sum part
    _ = _ := by
      rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg hC,lintegral_indicator hS]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
